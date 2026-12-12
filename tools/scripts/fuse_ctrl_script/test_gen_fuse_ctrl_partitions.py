# SPDX-License-Identifier: Apache-2.0
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
# http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

import hjson


SCRIPT_DIR = Path(__file__).resolve().parent
REPO_ROOT = SCRIPT_DIR.parents[2]
OUTPUT_DIRS = (
    "src/fuse_ctrl/data",
    "src/fuse_ctrl/doc",
    "src/fuse_ctrl/rtl",
    "src/integration/rtl",
)


class SeedOverrideTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        for directory in OUTPUT_DIRS:
            (self.root / directory).mkdir(parents=True, exist_ok=True)
        (self.root / "src/fuse_ctrl/templates").symlink_to(
            REPO_ROOT / "src/fuse_ctrl/templates", target_is_directory=True)

    def run_generator(self, seed=None):
        command = [
            sys.executable,
            str(SCRIPT_DIR / "gen_fuse_ctrl_partitions.py"),
            "-f", str(SCRIPT_DIR / "gen_fuse_ctrl_partitions.yml"),
        ]
        if seed is not None:
            command.extend(["--seed", str(seed)])
        return subprocess.run(
            command, cwd=self.root, capture_output=True, text=True,
            env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"), timeout=60)

    def generate(self, seed=None):
        result = self.run_generator(seed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return {
            str(path.relative_to(self.root)): path.read_bytes()
            for directory in OUTPUT_DIRS
            for path in (self.root / directory).rglob("*")
            if path.is_file()
        }

    def test_template_seed_is_default(self):
        default = self.generate()
        mmap = hjson.loads(default["src/fuse_ctrl/data/otp_ctrl_mmap.hjson"])
        self.assertEqual(self.generate(mmap["seed"]), default)

    def test_seed_override_changes_constants_and_is_reproducible(self):
        package = "src/fuse_ctrl/rtl/otp_ctrl_part_pkg.sv"
        default = self.generate()
        zero = self.generate(0)
        self.assertEqual(self.generate(0), zero)
        seed = (1 << 255) + 12345
        result = self.run_generator(seed)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertNotIn(str(seed), result.stdout + result.stderr)
        explicit = (self.root / package).read_bytes()
        for name in ("RndCnstKey", "RndCnstDigestConst", "RndCnstDigestIV"):
            with self.subTest(constant=name):
                pattern = rb"\b" + name.encode() + rb"\s*=\s*\{(.*?)\};"
                values = [
                    re.search(pattern, content, re.S).group(1)
                    for content in (default[package], zero[package], explicit)
                ]
                self.assertEqual(len(set(values)), 3)

    def test_invalid_seed_is_rejected_before_generation(self):
        for seed in ("invalid", "-1"):
            with self.subTest(seed=seed):
                result = self.run_generator(seed)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("--seed", result.stderr)
                self.assertIn("error:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)
                for directory in OUTPUT_DIRS:
                    self.assertEqual(list((self.root / directory).iterdir()), [])


if __name__ == "__main__":
    unittest.main()
