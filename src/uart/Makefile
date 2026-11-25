# Copyright 2026 Google LLC (chipsalliance project).
# Licensed under the Apache License, Version 2.0, see LICENSE for details.
# SPDX-License-Identifier: Apache-2.0
.PHONY: compile run cov_report clean vcs verdi smoke

# Pin shell invocation and clear bash startup/behavior variables before any $(shell ...) or recipe.
# Note: no Makefile can restrict pre-parse Make CLI flags (such as -f or --eval) or ambient
# MAKEFLAGS / GNUMAKEFLAGS / MAKEFILES (which GNU Make parses pre-startup and can inject
# command-line-origin variable overrides or include arbitrary makefiles, bypassing $(origin ...)
# guards). Automated callers forwarding untrusted inputs or running in untrusted environments must
# invoke make via `env -i` (clearing MAKEFLAGS, GNUMAKEFLAGS, and MAKEFILES) with a pinned PATH and
# an explicit allowlist of required EDA variables (e.g., VCS_HOME, LM_LICENSE_FILE, and
# LD_LIBRARY_PATH if required by VCS/Verdi).
override SHELL       := bash
override .SHELLFLAGS := -c
override BASH_ENV    :=
export LC_ALL        := C
unexport BASH_ENV ENV CDPATH GLOBIGNORE SHELLOPTS BASHOPTS BASH_XTRACEFD PS4 PROMPT_COMMAND IFS TMPDIR TMP TEMP GREP_OPTIONS LANG LC_COLLATE
unexport LD_PRELOAD LD_AUDIT LD_DYNAMIC_WEAK GCONV_PATH LOCPATH HOSTALIASES
unexport VCS_CC VCS_GCC VCS_CXX VCS_LD CC CXX CFLAGS CXXFLAGS LDFLAGS CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH LIBRARY_PATH COMPILER_PATH GCC_EXEC_PREFIX
unexport VCS_UVM_HOME UVM_HOME SYNOPSYS_SIM_SETUP SNPS_VCS_OPT SNPS_VERDI_OPT VCS_ARCH_OVERRIDE VCS_RUNTIME NOVAS_HOME VERDI_HOME NOVAS_INST_DIR NOVAS_LIBPATHS NOVAS_RC VERDI_RC URG_HOME UCLI_HOME
unexport PERL5OPT PERL5LIB PYTHONSTARTUP PYTHONPATH PYTHONHOME
override _BASH_FUNC_VARS := $(filter BASH_FUNC_%,$(.VARIABLES))
ifneq ($(_BASH_FUNC_VARS),)
  unexport $(_BASH_FUNC_VARS)
endif
ifneq ($(origin MAKE),default)
  $(error Overriding MAKE is not permitted (origin: $(origin MAKE)))
endif

override _MAKEFILE_PATH      := $(realpath $(firstword $(MAKEFILE_LIST)))
override _MAKEFILE_REPO_ROOT := $(realpath $(dir $(_MAKEFILE_PATH))/../..)
ifeq ($(_MAKEFILE_REPO_ROOT),)
  $(error Failed to resolve canonical repository root from MAKEFILE_LIST)
endif
override _MANAGED_OUT_ROOT   := $(_MAKEFILE_REPO_ROOT)/src/uart/out

# Accept overrideable inputs strictly from the Make command line and freeze with $(value ...)
# into simply-expanded literals before any expansion, RUN_NAME assignment, or export so ambient
# environment variables are ignored and embedded $(shell ...) payloads cannot execute.
ifeq ($(origin TEST),command line)
  override TEST := $(value TEST)
else
  override TEST := uart_base_test
endif
ifeq ($(origin SEQ),command line)
  override SEQ := $(value SEQ)
else
  override SEQ := uart_smoke_vseq
endif
ifeq ($(origin RUN_NAME),command line)
  override RUN_NAME := $(value RUN_NAME)
else
  override RUN_NAME := $(SEQ)
endif
ifeq ($(origin SEED),command line)
  override SEED := $(value SEED)
else
  override SEED := 1
endif
ifeq ($(origin COV),command line)
  override COV := $(value COV)
else
  override COV := 0
endif
ifeq ($(origin WAVES),command line)
  override WAVES := $(value WAVES)
else
  override WAVES :=
endif
ifeq ($(origin DUMP),command line)
  override DUMP := $(value DUMP)
else
  override DUMP :=
endif
ifeq ($(origin DEBUG),command line)
  override DEBUG := $(value DEBUG)
else
  override DEBUG :=
endif
ifeq ($(origin REG_DIR),command line)
  override REG_DIR := $(value REG_DIR)
else
  override REG_DIR :=
endif
ifeq ($(origin EXTRA_ARGS),command line)
  override EXTRA_ARGS := $(value EXTRA_ARGS)
else
  override EXTRA_ARGS :=
endif
ifeq ($(origin ARGS),command line)
  override ARGS := $(value ARGS)
else
  override ARGS :=
endif

override _SS_ROOT_ORIGIN := $(origin CALIPTRA_SS_ROOT)
ifneq ($(_SS_ROOT_ORIGIN),undefined)
  override CALIPTRA_SS_ROOT := $(value CALIPTRA_SS_ROOT)
else
  override CALIPTRA_SS_ROOT := $(_MAKEFILE_REPO_ROOT)
endif
override _CAL_ROOT_ORIGIN := $(origin CALIPTRA_ROOT)
ifneq ($(_CAL_ROOT_ORIGIN),undefined)
  override CALIPTRA_ROOT := $(value CALIPTRA_ROOT)
else
  override CALIPTRA_ROOT :=
endif

# Pure GNU Make fail-closed input validation (zero $(shell) calls; portable across GNU Make 3.81-4.4+)
override define _NL


endef
override _EMPTY          :=
override _SP             := $(_EMPTY) $(_EMPTY)
override _TAB            := $(_EMPTY)	$(_EMPTY)
override _IDENT_CHARS    := A B C D E F G H I J K L M N O P Q R S T U V W X Y Z \
                            a b c d e f g h i j k l m n o p q r s t u v w x y z \
                            0 1 2 3 4 5 6 7 8 9 _ . -
override _DIGIT_CHARS    := 0 1 2 3 4 5 6 7 8 9
override _HEX_CHARS      := 0 1 2 3 4 5 6 7 8 9 a b c d e f
override _PATH_CHARS     := $(_IDENT_CHARS) /
override _PLUSARG_CHARS  := $(_IDENT_CHARS) + =
override _STRIP_CHARS     = $(if $(1),$(call _STRIP_CHARS,$(wordlist 2,$(words $(1)),$(1)),$(subst $(firstword $(1)),,$(2))),$(2))
override _EXPLODE_DIGITS  = $(if $(1),$(call _EXPLODE_DIGITS,$(wordlist 2,$(words $(1)),$(1)),$(subst $(firstword $(1)),$(firstword $(1)) ,$(2))),$(2))
override _BAD_TIMEOUT_NS  = $(or $(call _STRIP_CHARS,$(_DIGIT_CHARS),$(1)),$(if $(subst 0,,$(1)),,zero),$(if $(wordlist 13,13,$(call _EXPLODE_DIGITS,$(_DIGIT_CHARS),$(1))),too_large))
override _BAD_IDENT       = $(or $(findstring $(_NL),$(1)),$(filter-out 1,$(words $(1))),$(filter-out 1,$(words X$(1)X)),$(filter -% .%,$(1)),$(call _STRIP_CHARS,$(_IDENT_CHARS),$(1)))
override _BAD_BOOL        = $(or $(findstring $(_NL),$(1)),$(filter-out 1,$(words $(1))),$(filter-out 1,$(words X$(1)X)),$(filter-out 0 1,$(1)))
override _BAD_SEED        = $(or $(findstring $(_NL),$(1)),$(filter-out 1,$(words $(1))),$(filter-out 1,$(words X$(1)X)),$(if $(filter random auto,$(1)),,$(call _STRIP_CHARS,$(_DIGIT_CHARS),$(1))))
override _BAD_PATH        = $(or $(findstring $(_NL),$(1)),$(filter-out 1,$(words $(1))),$(filter-out 1,$(words X$(1)X)),$(filter -%,$(1)),$(filter ..,$(subst /, ,$(1))),$(call _STRIP_CHARS,$(_PATH_CHARS),$(1)))

# Explicit allowlist of legitimate UART/CSR/negative-check testbench plusargs (blocks UVM report/factory
# overrides, VCS +vcs+/+fsdb*/+vpd*/+ucli*/+ntb_* directives, and all '-' VCS runtime flags).
# Functional coverage in standalone Make is controlled solely via COV=1.
# Only $value$plusargs boolean knobs accept '=0'/'=1'; $test$plusargs flags must be bare tokens.
override _ALLOWED_TESTS := uart_base_test
override _ALLOWED_SEQS  := \
  uart_common_vseq \
  uart_reg_access_err_vseq uart_smoke_vseq uart_tx_rx_vseq \
  uart_fifo_full_vseq uart_fifo_overflow_vseq uart_fifo_reset_vseq \
  uart_rx_oversample_vseq uart_intr_vseq uart_noise_filter_vseq \
  uart_rx_start_bit_filter_vseq uart_rx_parity_err_vseq uart_tx_ovrd_vseq \
  uart_loopback_vseq uart_perf_vseq uart_long_xfer_wo_dly_vseq \
  uart_axi_toggle_vseq uart_sec_cm_vseq uart_stress_all_vseq \
  uart_stress_all_with_rand_reset_vseq
override _ALLOWED_BOOL_PLUSARGS := +en_scb +zero_delays
override _CSR_SUITE_FLAGS := \
  +csr_hw_reset +csr_rw +csr_bit_bash +csr_aliasing \
  +run_same_csr_outstanding +run_csr_mem_rw_with_rand_reset
override _ALLOWED_FLAG_PLUSARGS := \
  $(_CSR_SUITE_FLAGS) +run_intr_test \
  +run_sec_cm +run_sec_cm_fi \
  +inject_invalid_id +inject_en_assert_x +inject_uncaught_d2h_intg_fault \
  +force_rtl_sva_x_fault +force_rxidle_stuck_1 +force_spurious_tx_while_disabled \
  +force_csr_status_reset_fault +force_csr_re_enable_chk_on_reset \
  +inject_corrupt_byte +inject_corrupt_rx_byte +inject_corrupt_tx_byte +inject_corrupt_status
override _ALLOWED_UVM_VERBOSITIES := UVM_NONE UVM_LOW UVM_MEDIUM UVM_HIGH UVM_FULL UVM_DEBUG

override _CHECK_KV_PLUSARG = $(if $(filter-out 3,$(words $(1))),bad_kv,$(if $(filter $(_ALLOWED_BOOL_PLUSARGS),$(word 1,$(1))),$(filter-out 0 1,$(word 3,$(1))),$(if $(filter +test_timeout_ns,$(word 1,$(1))),$(call _BAD_TIMEOUT_NS,$(word 3,$(1))),$(if $(filter +UVM_VERBOSITY,$(word 1,$(1))),$(filter-out $(_ALLOWED_UVM_VERBOSITIES),$(word 3,$(1))),bad_key))))
override _BAD_PLUSARG_TOK  = $(if $(findstring =,$(1)),$(call _CHECK_KV_PLUSARG,$(subst =, = ,$(1))),$(filter-out $(_ALLOWED_FLAG_PLUSARGS),$(1)))
override _BAD_PLUSARGS     = $(or $(findstring $(_NL),$(1)),$(call _STRIP_CHARS,$(_PLUSARG_CHARS),$(subst $(_SP),,$(subst $(_TAB),,$(1)))),$(strip $(foreach t,$(1),$(call _BAD_PLUSARG_TOK,$(t)))))

$(if $(call _BAD_PATH,$(_MAKEFILE_REPO_ROOT)),$(error Invalid resolved repository root ($(_MAKEFILE_REPO_ROOT)): must match ^[A-Za-z0-9_./-]+$$ without leading '-' or '..' segments))
$(if $(call _BAD_PATH,$(MAKE)),$(error Invalid MAKE executable path ($(MAKE))))
ifneq ($(findstring /,$(MAKE)),)
  override _REAL_MAKE_BIN := $(realpath $(MAKE))
  ifeq ($(_REAL_MAKE_BIN),)
    $(error MAKE executable ($(MAKE)) does not exist)
  endif
  $(if $(call _BAD_PATH,$(_REAL_MAKE_BIN)),$(error Invalid resolved MAKE executable path ($(_REAL_MAKE_BIN))))
  override _MAKE_BIN := $(_REAL_MAKE_BIN)
else
  override _MAKE_BIN := $(MAKE)
endif
override _SUBMAKE_COMMON_ARGS = CALIPTRA_SS_ROOT="$$CALIPTRA_SS_ROOT" CALIPTRA_ROOT="$$CALIPTRA_ROOT" BUILD_DIR="$$BUILD_DIR" COV_DIR="$$COV_DIR" $(if $(REG_DIR),REG_DIR="$$REG_DIR",)
$(foreach v,TEST SEQ RUN_NAME,$(if $(call _BAD_IDENT,$($(v))),$(error Invalid or empty $(v): must match ^[A-Za-z0-9_][A-Za-z0-9_.-]*$$)))
ifeq ($(filter $(_ALLOWED_TESTS),$(TEST)),)
  $(error Invalid TEST ($(TEST)): permitted values are $(_ALLOWED_TESTS))
endif
ifeq ($(filter $(_ALLOWED_SEQS),$(SEQ)),)
  $(error Invalid SEQ ($(SEQ)): must be an allowlisted runnable UART virtual sequence class)
endif
$(foreach v,COV WAVES DUMP DEBUG,$(if $($(v)),$(if $(call _BAD_BOOL,$($(v))),$(error Invalid $(v): must be 0 or 1))))
$(if $(SEED),$(if $(call _BAD_SEED,$(SEED)),$(error Invalid SEED: must be random, auto, or unsigned integer)))
$(foreach v,EXTRA_ARGS ARGS,$(if $($(v)),$(if $(call _BAD_PLUSARGS,$($(v))),$(error Invalid $(v): only allowlisted UART/CSR testbench +plusargs are permitted))))
override EXTRA_ARGS := $(strip $(EXTRA_ARGS))
override ARGS       := $(strip $(ARGS))
ifeq ($(SEQ),uart_common_vseq)
  ifeq ($(filter $(_CSR_SUITE_FLAGS) +run_intr_test +run_sec_cm +run_sec_cm_fi,$(EXTRA_ARGS) $(ARGS)),)
    $(error Invalid SEQ=uart_common_vseq: requires an allowlisted CSR suite flag, +run_intr_test, +run_sec_cm, or +run_sec_cm_fi)
  endif
endif
ifneq ($(filter +en_scb=0,$(EXTRA_ARGS) $(ARGS)),)
  ifneq ($(SEQ),uart_common_vseq)
    $(error Invalid +en_scb=0: permitted only when SEQ=uart_common_vseq with a CSR suite flag)
  endif
  ifeq ($(filter $(_CSR_SUITE_FLAGS),$(EXTRA_ARGS) $(ARGS)),)
    $(error Invalid +en_scb=0: requires an allowlisted CSR suite flag (+csr_*, +run_same_csr_outstanding, or +run_csr_mem_rw_with_rand_reset))
  endif
  ifneq ($(filter +run_sec_cm +run_sec_cm_fi +run_intr_test,$(EXTRA_ARGS) $(ARGS)),)
    $(error Invalid +en_scb=0: cannot be combined with +run_sec_cm, +run_sec_cm_fi, or +run_intr_test)
  endif
endif

# Resolve and validate CALIPTRA_SS_ROOT and CALIPTRA_ROOT via $(realpath ...).
# Ambient CALIPTRA_SS_ROOT / CALIPTRA_ROOT are accepted only when they match this checkout's
# repository root / default third_party/caliptra-rtl path; distinct values require command line.
ifeq ($(CALIPTRA_SS_ROOT),)
  override CALIPTRA_SS_ROOT := $(_MAKEFILE_REPO_ROOT)
else
  $(if $(call _BAD_PATH,$(CALIPTRA_SS_ROOT)),$(error Invalid CALIPTRA_SS_ROOT: must match ^[A-Za-z0-9_./-]+$$ without leading '-' or '..' segments))
  override _REAL_SS_ARG := $(realpath $(CALIPTRA_SS_ROOT))
  ifeq ($(_REAL_SS_ARG),)
    $(error CALIPTRA_SS_ROOT ($(CALIPTRA_SS_ROOT)) does not exist)
  endif
  $(if $(call _BAD_PATH,$(_REAL_SS_ARG)),$(error Invalid resolved CALIPTRA_SS_ROOT ($(_REAL_SS_ARG)): must match ^[A-Za-z0-9_./-]+$$ without leading '-' or '..' segments))
  ifneq ($(_SS_ROOT_ORIGIN),command line)
    ifneq ($(_REAL_SS_ARG),$(_MAKEFILE_REPO_ROOT))
      $(error Ambient CALIPTRA_SS_ROOT ($(CALIPTRA_SS_ROOT)) does not match Makefile repository root ($(_MAKEFILE_REPO_ROOT)))
    endif
  endif
  override CALIPTRA_SS_ROOT := $(_REAL_SS_ARG)
endif
ifeq (,$(wildcard $(CALIPTRA_SS_ROOT)/src/uart))
  $(error CALIPTRA_SS_ROOT ($(CALIPTRA_SS_ROOT)) does not point to a valid repo root containing src/uart)
endif
override _DEFAULT_CALIPTRA_ROOT := $(realpath $(CALIPTRA_SS_ROOT)/third_party/caliptra-rtl)
ifneq ($(CALIPTRA_ROOT),)
  $(if $(call _BAD_PATH,$(CALIPTRA_ROOT)),$(error Invalid CALIPTRA_ROOT: must match ^[A-Za-z0-9_./-]+$$ without leading '-' or '..' segments))
  override _RAW_CALIPTRA_ROOT := $(CALIPTRA_ROOT)
else
  override _RAW_CALIPTRA_ROOT := $(CALIPTRA_SS_ROOT)/third_party/caliptra-rtl
endif
override _REAL_CALIPTRA_ROOT := $(realpath $(_RAW_CALIPTRA_ROOT))
ifeq ($(_REAL_CALIPTRA_ROOT),)
  $(error CALIPTRA_ROOT ($(_RAW_CALIPTRA_ROOT)) does not exist; ensure third_party/caliptra-rtl submodule is initialized!)
endif
$(if $(call _BAD_PATH,$(_REAL_CALIPTRA_ROOT)),$(error Invalid resolved CALIPTRA_ROOT ($(_REAL_CALIPTRA_ROOT)): must match ^[A-Za-z0-9_./-]+$$ without leading '-' or '..' segments))
ifneq ($(CALIPTRA_ROOT),)
  ifneq ($(_CAL_ROOT_ORIGIN),command line)
    ifneq ($(_REAL_CALIPTRA_ROOT),$(_DEFAULT_CALIPTRA_ROOT))
      $(error Ambient CALIPTRA_ROOT ($(CALIPTRA_ROOT)) does not match $(CALIPTRA_SS_ROOT)/third_party/caliptra-rtl; pass CALIPTRA_ROOT=... on the command line to override)
    endif
  endif
endif
override CALIPTRA_ROOT := $(_REAL_CALIPTRA_ROOT)
ifeq (,$(wildcard $(CALIPTRA_ROOT)/src/caliptra_prim))
  $(error CALIPTRA_ROOT ($(CALIPTRA_ROOT)) does not contain src/caliptra_prim; ensure third_party/caliptra-rtl submodule is initialized!)
endif
export CALIPTRA_ROOT

override _UART_VF_FILE  := $(CALIPTRA_SS_ROOT)/src/uart/config/uart_tb_flat.vf
override _UART_COV_EXCL := $(CALIPTRA_SS_ROOT)/src/uart/dv/cov/uart_cov_excl.el

# Confine all output directories strictly beneath this Makefile's managed output root
# ($(_MAKEFILE_REPO_ROOT)/src/uart/out) and forbid dot-prefixed segments inside it.
override _CHECK_MANAGED_PATH = $(if $(filter $(_MANAGED_OUT_ROOT)/%,$(1)),$(filter .%,$(subst /, ,$(patsubst $(_MANAGED_OUT_ROOT)/%,%,$(1)))),outside_managed_root)
override _BAD_DIR            = $(or $(call _BAD_PATH,$(1)),$(call _CHECK_MANAGED_PATH,$(abspath $(1))),$(if $(realpath $(1)),$(call _CHECK_MANAGED_PATH,$(realpath $(1)))))

# Optional command-line REG_DIR strictly under $(_MANAGED_OUT_ROOT) (ambient env vars are ignored).
ifneq ($(REG_DIR),)
  $(if $(call _BAD_DIR,$(REG_DIR)),$(error Invalid REG_DIR: must be a subdirectory under $(_MANAGED_OUT_ROOT) without dot-prefixed segments))
  override REG_DIR      := $(abspath $(REG_DIR))
  override _ABS_REG_DIR := $(REG_DIR)
else
  override _ABS_REG_DIR := $(_MANAGED_OUT_ROOT)
endif
override RUN_BASE_DIR := $(_ABS_REG_DIR)/

ifeq ($(origin BUILD_DIR),command line)
  override BUILD_DIR := $(value BUILD_DIR)
else
  override BUILD_DIR := $(_ABS_REG_DIR)/build_vcs
endif
ifeq ($(origin COV_DIR),command line)
  override COV_DIR := $(value COV_DIR)
else
  override COV_DIR := $(_ABS_REG_DIR)/cov_db.vdb
endif
ifeq ($(origin COV_REPORT_DIR),command line)
  override COV_REPORT_DIR := $(value COV_REPORT_DIR)
else
  override COV_REPORT_DIR := $(_ABS_REG_DIR)/cov_report
endif

$(foreach v,BUILD_DIR COV_DIR COV_REPORT_DIR,$(if $(call _BAD_DIR,$($(v))),$(error Invalid $(v): must be a subdirectory under $(_MANAGED_OUT_ROOT) without dot-prefixed segments)))
override BUILD_DIR      := $(abspath $(BUILD_DIR))
override COV_DIR        := $(abspath $(COV_DIR))
override COV_REPORT_DIR := $(abspath $(COV_REPORT_DIR))

# Unconditionally clear internal derived VCS/seed variables so ambient environment cannot inject flags.
override RAND_TAG           :=
override SEED_ARG           :=
override DVSIM_VCS_DIR      :=
override _UART_COV_CFG      :=
override VCS_COV_ENABLED    :=
override VCS_COV_HIER_FILES :=
override VCS_COV_FSM_FILE   :=
override VCS_DEBUG          :=
override VCS_RUN_WAVES      :=

# Handle SEED parameter and run directory naming (<seedno>.run_<run_name>).
# For SEED=random|auto, generate RAND_TAG inside _SAFE_ENV_PRELUDE (after umask 077 and PATH checks)
# so this Makefile executes zero parse-time $(shell ...) commands.
ifneq ($(SEED),)
  ifeq ($(filter random auto,$(SEED)),$(SEED))
    override RAND_TAG     :=
    override SEED_ARG     := +ntb_random_seed_automatic
    override RUN_DIR      :=
    override CM_TEST_NAME :=
  else
    override SEED_ARG     := +ntb_random_seed=$(SEED)
    override RUN_DIR      := $(RUN_BASE_DIR)$(SEED).run_$(RUN_NAME)
    override CM_TEST_NAME := $(RUN_NAME)_seed$(SEED)
  endif
else
  override SEED_ARG     :=
  override RUN_DIR      := $(RUN_BASE_DIR)1.run_$(RUN_NAME)
  override CM_TEST_NAME := $(RUN_NAME)_seed1
endif

# Coverage flags (aligned with dvsim cover.cfg + common_cov_excl.cfg + uart_cover.cfg).
# Fall back to ${CALIPTRA_ROOT}/tools/dvsim/tools/vcs when the nix develop symlink tools/dvsim is absent.
ifneq ($(filter 1, $(COV)),)
  override _RAW_DVSIM_VCS_DIR  := $(if $(wildcard $(CALIPTRA_SS_ROOT)/tools/dvsim/tools/vcs/cover.cfg),$(CALIPTRA_SS_ROOT)/tools/dvsim/tools/vcs,$(CALIPTRA_ROOT)/tools/dvsim/tools/vcs)
  override _REAL_DVSIM_VCS_DIR := $(realpath $(_RAW_DVSIM_VCS_DIR))
  ifeq ($(_REAL_DVSIM_VCS_DIR),)
    $(error Missing $(_RAW_DVSIM_VCS_DIR)/cover.cfg required by VCS -cm_hier (DUT-only +tree tb.dut is supplied by dv/cov/uart_cover.cfg)!)
  endif
  $(if $(call _BAD_PATH,$(_REAL_DVSIM_VCS_DIR)),$(error Invalid resolved DVSIM_VCS_DIR ($(_REAL_DVSIM_VCS_DIR)): must match ^[A-Za-z0-9_./-]+$$ without leading '-' or '..' segments))
  override DVSIM_VCS_DIR := $(_REAL_DVSIM_VCS_DIR)
  ifeq (,$(wildcard $(DVSIM_VCS_DIR)/cover.cfg))
    $(error Missing $(DVSIM_VCS_DIR)/cover.cfg required by VCS -cm_hier (DUT-only +tree tb.dut is supplied by dv/cov/uart_cover.cfg)!)
  endif
  ifeq (,$(wildcard $(DVSIM_VCS_DIR)/common_cov_excl.cfg))
    $(error Missing $(DVSIM_VCS_DIR)/common_cov_excl.cfg required by VCS -cm_hier!)
  endif
  override _UART_COV_CFG      := $(CALIPTRA_SS_ROOT)/src/uart/dv/cov/uart_cover.cfg
  override VCS_COV_HIER_FILES := $(DVSIM_VCS_DIR)/cover.cfg+$(DVSIM_VCS_DIR)/common_cov_excl.cfg+$(_UART_COV_CFG)
  override VCS_COV_FSM_FILE   := $(wildcard $(DVSIM_VCS_DIR)/fsm_reset_cov.cfg)
  override VCS_COV_ENABLED    := 1
endif

ifneq ($(filter 1, $(WAVES) $(DUMP) $(DEBUG)),)
  override VCS_DEBUG     := -debug_access+all -kdb +memcbk +define+VCS_DEBUG
  override VCS_RUN_WAVES := +fsdb+mda +fsdb+mda_depth=0 +fsdb+struct
endif

# Export validated inputs and derived paths after all assignments so recipes read env vars directly.
export TEST SEQ RUN_NAME SEED RAND_TAG COV WAVES DUMP DEBUG REG_DIR EXTRA_ARGS ARGS
export _MAKE_BIN _MAKEFILE_PATH _MAKEFILE_REPO_ROOT _MANAGED_OUT_ROOT
export CALIPTRA_SS_ROOT BUILD_DIR COV_DIR COV_REPORT_DIR RUN_BASE_DIR RUN_DIR CM_TEST_NAME SEED_ARG
export DVSIM_VCS_DIR _UART_COV_CFG VCS_DEBUG VCS_COV_ENABLED VCS_COV_HIER_FILES VCS_COV_FSM_FILE _UART_VF_FILE _UART_COV_EXCL

# Inlined inside each target's single shell invocation with umask 077 so validation, directory
# creation, ownership/mode checks, and tool execution stay in one subshell without split-line gaps.
override define _SAFE_ENV_PRELUDE
umask 077; \
set -euo pipefail; \
_RUN_DIR_RE='^([0-9]+|(random|auto)_[0-9]+_[0-9a-f]{16})\.run_[A-Za-z0-9_][A-Za-z0-9_.-]*$$'; \
_check_mode_private() { \
	local m; \
	m=$$(stat -c '%a' -- "$$1"); \
	(( (8#$$m & 8#022) == 0 )) || { echo "Error: refusing group/world-writable path: $$1 (mode $$m)" >&2; exit 1; }; \
}; \
_check_repo_owner_and_mode() { \
	local p="$$1"; \
	if [ ! -O "$$p" ] && [ "$$(stat -c '%u' -- "$$p")" != "0" ]; then \
		echo "Error: repository input must be owned by caller or root: $$p" >&2; exit 1; \
	fi; \
	_check_mode_private "$$p"; \
}; \
_check_ancestors_safe() { \
	local target="$$1" cur="" _p uid; \
	[[ "$$target" == /* ]] || { echo "Error: expected canonical absolute path: $$target" >&2; exit 1; }; \
	[ -d "/" ] && [ "$$(stat -c '%u' -- /)" = "0" ] || { echo "Error: unsafe root directory /" >&2; exit 1; }; \
	_check_mode_private "/"; \
	IFS='/' read -r -a _aparts <<< "$${target#/}"; \
	for _p in "$${_aparts[@]}"; do \
		[ -z "$$_p" ] && continue; \
		cur="$$cur/$$_p"; \
		[ -d "$$cur" ] && [ ! -L "$$cur" ] || { echo "Error: unsafe or symlinked directory component: $$cur" >&2; exit 1; }; \
		uid=$$(stat -c '%u' -- "$$cur"); \
		if [ ! -O "$$cur" ] && [ "$$uid" != "0" ]; then \
			echo "Error: directory must be owned by caller or root: $$cur" >&2; exit 1; \
		fi; \
		if [ "$$cur" != "$$target" ] && [ "$$uid" = "0" ] && [ -k "$$cur" ]; then \
			continue; \
		fi; \
		_check_mode_private "$$cur"; \
	done; \
}; \
_check_confined_repo_entry() { \
	local root="$$1" rel="$$2" kind="$$3" cur="$$1" _p rpath n idx=0; \
	[[ "$$rel" =~ ^[A-Za-z0-9_./-]+$$ ]] || { echo "Error: disallowed character in repo path: $$root/$$rel" >&2; exit 1; }; \
	IFS='/' read -r -a _rparts <<< "$$rel"; \
	n=$${#_rparts[@]}; \
	(( n > 0 )) || { echo "Error: empty repo path under $$root" >&2; exit 1; }; \
	for _p in "$${_rparts[@]}"; do \
		idx=$$((idx + 1)); \
		if [ -z "$$_p" ] || [ "$$_p" = "." ] || [ "$$_p" = ".." ]; then \
			echo "Error: invalid segment in repo path: $$root/$$rel" >&2; exit 1; \
		fi; \
		cur="$$cur/$$_p"; \
		[ ! -L "$$cur" ] || { echo "Error: refusing symlinked repository input component: $$cur" >&2; exit 1; }; \
		if (( idx < n )) || [ "$$kind" = "dir" ]; then \
			[ -d "$$cur" ] && [ -r "$$cur" ] || { echo "Error: repository directory must be readable: $$cur" >&2; exit 1; }; \
		else \
			[ -f "$$cur" ] && [ -r "$$cur" ] || { echo "Error: repository file must be a readable regular file: $$cur" >&2; exit 1; }; \
		fi; \
		_check_repo_owner_and_mode "$$cur"; \
	done; \
	rpath=$$(realpath -e -- "$$cur"); \
	case "$$rpath" in \
		"$$root"/*) ;; \
		*) echo "Error: repository input escapes root $$root: $$rpath" >&2; exit 1;; \
	esac; \
}; \
_check_confined_repo_file() { \
	_check_confined_repo_entry "$$1" "$$2" file; \
}; \
_check_confined_repo_tree() { \
	local root="$$1" rel="$$2" key _entry rpath; \
	_check_confined_repo_entry "$$root" "$$rel" dir; \
	key="$$root/$$rel"; \
	if [ -n "$${_checked_incdirs["$$key"]+x}" ]; then return 0; fi; \
	_checked_incdirs["$$key"]=1; \
	while IFS= read -r -d '' _entry; do \
		[ ! -L "$$_entry" ] || { echo "Error: refusing symlink inside repository include tree: $$_entry" >&2; exit 1; }; \
		( [ -f "$$_entry" ] || [ -d "$$_entry" ] ) && [ -r "$$_entry" ] || { echo "Error: repository include tree entry must be a readable file or dir: $$_entry" >&2; exit 1; }; \
		_check_repo_owner_and_mode "$$_entry"; \
		rpath=$$(realpath -e -- "$$_entry"); \
		case "$$rpath" in \
			"$$root"/*) ;; \
			*) echo "Error: repository include tree entry escapes root $$root: $$rpath" >&2; exit 1;; \
		esac; \
	done < <(find -P "$$key" -print0); \
}; \
_check_vf_entries() { \
	local vf="$$1" _line _rel _pfx_ss _pfx_root _pfx_inc_ss _pfx_inc_root; \
	local -A _checked_incdirs=(); \
	_pfx_ss='$$CALIPTRA_SS_ROOT/'; \
	_pfx_root='$$CALIPTRA_ROOT/'; \
	_pfx_inc_ss='+incdir+$$CALIPTRA_SS_ROOT/'; \
	_pfx_inc_root='+incdir+$$CALIPTRA_ROOT/'; \
	while IFS= read -r _line || [ -n "$$_line" ]; do \
		case "$$_line" in \
			""|"//"*) continue;; \
			"$$_pfx_inc_ss"*) _check_confined_repo_tree "$$CALIPTRA_SS_ROOT" "$${_line#"$$_pfx_inc_ss"}";; \
			"$$_pfx_inc_root"*) _check_confined_repo_tree "$$CALIPTRA_ROOT" "$${_line#"$$_pfx_inc_root"}";; \
			"$$_pfx_ss"*) _rel="$${_line#"$$_pfx_ss"}"; _check_confined_repo_entry "$$CALIPTRA_SS_ROOT" "$$_rel" file; case "$$_rel" in */*) _check_confined_repo_tree "$$CALIPTRA_SS_ROOT" "$${_rel%/*}";; esac;; \
			"$$_pfx_root"*) _rel="$${_line#"$$_pfx_root"}"; _check_confined_repo_entry "$$CALIPTRA_ROOT" "$$_rel" file; case "$$_rel" in */*) _check_confined_repo_tree "$$CALIPTRA_ROOT" "$${_rel%/*}";; esac;; \
			*) echo "Error: disallowed directive or unanchored path in filelist $$vf: $$_line" >&2; exit 1;; \
		esac; \
	done < "$$vf"; \
}; \
_check_mode_no_world_write() { \
	local m; \
	m=$$(stat -c '%a' -- "$$1"); \
	(( (8#$$m & 8#002) == 0 )) || { echo "Error: refusing world-writable PATH component: $$1 (mode $$m)" >&2; exit 1; }; \
}; \
_check_ancestors_nonwritable() { \
	local target="$$1" cur="" _p uid; \
	[[ "$$target" == /* ]] || { echo "Error: expected canonical absolute path: $$target" >&2; exit 1; }; \
	[ -d "/" ] && [ "$$(stat -c '%u' -- /)" = "0" ] || { echo "Error: unsafe root directory /" >&2; exit 1; }; \
	_check_mode_no_world_write "/"; \
	IFS='/' read -r -a _aparts <<< "$${target#/}"; \
	for _p in "$${_aparts[@]}"; do \
		[ -z "$$_p" ] && continue; \
		cur="$$cur/$$_p"; \
		[ -d "$$cur" ] && [ ! -L "$$cur" ] || { echo "Error: unsafe or symlinked directory component: $$cur" >&2; exit 1; }; \
		uid=$$(stat -c '%u' -- "$$cur"); \
		if [ "$$cur" != "$$target" ] && [ "$$uid" = "0" ] && [ -k "$$cur" ]; then \
			continue; \
		fi; \
		_check_mode_no_world_write "$$cur"; \
	done; \
}; \
_check_path_safe() { \
	local _pe _rpe _cur _comp _uid; \
	[ -n "$${PATH:-}" ] || { echo "Error: PATH must not be empty" >&2; exit 1; }; \
	case ":$$PATH:" in *"::"*) echo "Error: refusing empty segment in PATH" >&2; exit 1;; esac; \
	IFS=':' read -r -a _path_entries <<< "$$PATH"; \
	for _pe in "$${_path_entries[@]}"; do \
		[[ "$$_pe" == /* ]] || { echo "Error: refusing non-absolute PATH entry: $$_pe" >&2; exit 1; }; \
		case "$$_pe" in */..|*/../*) echo "Error: refusing '..' segment in PATH entry: $$_pe" >&2; exit 1;; esac; \
		while [ "$$_pe" != "/" ] && [[ "$$_pe" == */ ]]; do _pe=$${_pe%/}; done; \
		_cur=""; \
		IFS='/' read -r -a _pe_parts <<< "$${_pe#/}"; \
		for _comp in "$${_pe_parts[@]}"; do \
			[ -z "$$_comp" ] && continue; \
			_cur="$$_cur/$$_comp"; \
			if [ ! -e "$$_cur" ] && [ ! -L "$$_cur" ]; then \
				break; \
			fi; \
			if [ -L "$$_cur" ]; then \
				_rpe=$$(realpath -e -- "$$_cur") || { echo "Error: refusing dangling symlink in PATH: $$_cur" >&2; exit 1; }; \
				_check_ancestors_nonwritable "$$_rpe"; \
			elif [ -d "$$_cur" ]; then \
				_uid=$$(stat -c '%u' -- "$$_cur"); \
				if [ "$$_cur" != "$$_pe" ] && [ "$$_uid" = "0" ] && [ -k "$$_cur" ]; then \
					continue; \
				fi; \
				_check_mode_no_world_write "$$_cur"; \
			else \
				echo "Error: non-directory PATH component: $$_cur" >&2; exit 1; \
			fi; \
		done; \
		if [ -e "$$_pe" ] || [ -L "$$_pe" ]; then \
			_rpe=$$(realpath -e -- "$$_pe") || { echo "Error: unsafe PATH entry: $$_pe" >&2; exit 1; }; \
			_check_ancestors_nonwritable "$$_rpe"; \
		fi; \
	done; \
}; \
_check_safe_reg_file() { \
	[ -f "$$1" ] && [ ! -L "$$1" ] && [ -O "$$1" ] || { echo "Error: unsafe or non-owned file: $$1" >&2; exit 1; }; \
	_check_mode_private "$$1"; \
}; \
_check_safe_existing_dir() { \
	[ -d "$$1" ] && [ ! -L "$$1" ] && [ -O "$$1" ] || { echo "Error: unsafe or non-owned directory: $$1" >&2; exit 1; }; \
	_check_mode_private "$$1"; \
}; \
_check_path_safe; \
case "$$_MAKE_BIN" in \
	*/*) _check_mode_no_world_write "$$_MAKE_BIN";; \
	*) _resolved_make=$$(type -P -- "$$_MAKE_BIN") || { echo "Error: MAKE executable not found on PATH: $$_MAKE_BIN" >&2; exit 1; }; \
	   _resolved_make=$$(realpath -e -- "$$_resolved_make"); \
	   _check_ancestors_nonwritable "$$(dirname -- "$$_resolved_make")"; \
	   _check_mode_no_world_write "$$_resolved_make";; \
esac; \
if [ "$$SEED" = "random" ] || [ "$$SEED" = "auto" ]; then \
	RAND_TAG=$$(printf '%s_%s' "$$(date +%s%N | cut -c1-13)" "$$(od -An -tx1 -N8 /dev/urandom | tr -d ' \n')"); \
	[[ "$$RAND_TAG" =~ ^[0-9]+_[0-9a-f]{16}$$ ]] || { echo "Error: invalid RAND_TAG: $$RAND_TAG" >&2; exit 1; }; \
	RUN_DIR="$${RUN_BASE_DIR}$${SEED}_$${RAND_TAG}.run_$${RUN_NAME}"; \
	CM_TEST_NAME="$${RUN_NAME}_seed$${SEED}_$${RAND_TAG}"; \
fi; \
_mark_cov_db_dir() { \
	if [ -n "$$VCS_COV_ENABLED" ] && [ -d "$$COV_DIR" ] && [ ! -L "$$COV_DIR" ]; then \
		_check_safe_existing_dir "$$COV_DIR"; \
		if [ -e "$$COV_DIR/.uart_dv_managed" ] || [ -L "$$COV_DIR/.uart_dv_managed" ]; then \
			_check_managed_marker "$$COV_DIR" cov_db; \
		fi; \
		rm -f -- "$$COV_DIR/.uart_dv_managed"; \
		printf '%s\n' "cov_db" > "$$COV_DIR/.uart_dv_managed"; \
	fi; \
}; \
_emit_build_provenance() { \
	printf 'CALIPTRA_SS_ROOT=%s\nCALIPTRA_ROOT=%s\n_UART_VF_FILE=%s\nVCS_DEBUG=%s\nVCS_COV_ENABLED=%s\nVCS_COV_HIER_FILES=%s\nVCS_COV_FSM_FILE=%s\nCOV_DIR=%s\n' \
		"$$CALIPTRA_SS_ROOT" "$$CALIPTRA_ROOT" "$$_UART_VF_FILE" "$$VCS_DEBUG" "$$VCS_COV_ENABLED" "$$VCS_COV_HIER_FILES" "$$VCS_COV_FSM_FILE" "$${VCS_COV_ENABLED:+$$COV_DIR}"; \
}; \
for _root in "$$_MAKEFILE_REPO_ROOT" "$$CALIPTRA_SS_ROOT" "$$CALIPTRA_ROOT"; do \
	_check_ancestors_safe "$$_root"; \
	[ -r "$$_root" ] || { echo "Error: repository root is not readable: $$_root" >&2; exit 1; }; \
done; \
for _mdir in "$$_MAKEFILE_REPO_ROOT/src" "$$_MAKEFILE_REPO_ROOT/src/uart"; do \
	[ -d "$$_mdir" ] && [ -r "$$_mdir" ] && [ ! -L "$$_mdir" ] || { echo "Error: unsafe or symlinked output ancestor: $$_mdir" >&2; exit 1; }; \
	_check_repo_owner_and_mode "$$_mdir"; \
done; \
_check_confined_repo_file "$$CALIPTRA_SS_ROOT" "src/uart/config/uart_tb_flat.vf"; \
_check_confined_repo_file "$$CALIPTRA_SS_ROOT" "src/uart/dv/cov/uart_cov_excl.el"; \
if [ -n "$$VCS_COV_ENABLED" ]; then \
	case "$$DVSIM_VCS_DIR" in \
		"$$CALIPTRA_SS_ROOT"/*|"$$CALIPTRA_ROOT"/*) \
			_check_ancestors_safe "$$DVSIM_VCS_DIR";; \
		/nix/store/*) \
			_check_ancestors_safe "$$DVSIM_VCS_DIR"; \
			[ "$$(stat -c '%u' -- "$$DVSIM_VCS_DIR")" = "0" ] || { echo "Error: /nix/store DVSIM_VCS_DIR must be root-owned: $$DVSIM_VCS_DIR" >&2; exit 1; };; \
		*) \
			echo "Error: resolved DVSIM_VCS_DIR escapes allowed roots: $$DVSIM_VCS_DIR" >&2; exit 1;; \
	esac; \
	[ -r "$$DVSIM_VCS_DIR" ] || { echo "Error: DVSIM_VCS_DIR is not readable: $$DVSIM_VCS_DIR" >&2; exit 1; }; \
	_check_confined_repo_file "$$DVSIM_VCS_DIR" "cover.cfg"; \
	_check_confined_repo_file "$$DVSIM_VCS_DIR" "common_cov_excl.cfg"; \
	_check_confined_repo_file "$$CALIPTRA_SS_ROOT" "src/uart/dv/cov/uart_cover.cfg"; \
	if [ -n "$$VCS_COV_FSM_FILE" ]; then \
		_check_confined_repo_file "$$DVSIM_VCS_DIR" "fsm_reset_cov.cfg"; \
	fi; \
fi; \
if [ -L "$$_MANAGED_OUT_ROOT" ]; then \
	echo "Error: refusing symlinked managed output root: $$_MANAGED_OUT_ROOT" >&2; exit 1; \
elif [ -e "$$_MANAGED_OUT_ROOT" ]; then \
	_check_safe_existing_dir "$$_MANAGED_OUT_ROOT"; \
fi; \
_check_managed_dir() { \
	local d="$$1" cur="$$_MANAGED_OUT_ROOT" rel _p rpath n idx=0; \
	case "$$d" in \
		"$$_MANAGED_OUT_ROOT"/*) rel=$${d#"$$_MANAGED_OUT_ROOT/"};; \
		*) echo "Error: output path outside managed root: $$d" >&2; exit 1;; \
	esac; \
	IFS='/' read -r -a _parts <<< "$$rel"; \
	n=$${#_parts[@]}; \
	for _p in "$${_parts[@]}"; do \
		idx=$$((idx + 1)); \
		[ -z "$$_p" ] && continue; \
		[[ "$$_p" != .* ]] || { echo "Error: refusing dot-prefixed output component: $$cur/$$_p" >&2; exit 1; }; \
		cur="$$cur/$$_p"; \
		if [ -L "$$cur" ]; then \
			echo "Error: refusing symlink path component: $$cur" >&2; exit 1; \
		elif [ -e "$$cur" ]; then \
			_check_safe_existing_dir "$$cur"; \
			if (( idx < n )) && ( [ -e "$$cur/.uart_dv_managed" ] || [ -L "$$cur/.uart_dv_managed" ] ); then \
				echo "Error: refusing to nest output path inside managed directory: $$cur" >&2; exit 1; \
			fi; \
		fi; \
	done; \
	rpath=$$(realpath -m -- "$$d"); \
	case "$$rpath" in \
		"$$_MANAGED_OUT_ROOT"/*) ;; \
		*) echo "Error: resolved path escapes managed root: $$rpath" >&2; exit 1;; \
	esac; \
}; \
_check_paths_disjoint() { \
	local a="$$1" b="$$2"; \
	if [ "$$a" = "$$b" ]; then \
		echo "Error: managed output paths must be disjoint: $$a" >&2; exit 1; \
	fi; \
	case "$$a" in "$$b"/*) echo "Error: managed output path $$a cannot be nested inside $$b" >&2; exit 1;; esac; \
	case "$$b" in "$$a"/*) echo "Error: managed output path $$b cannot be nested inside $$a" >&2; exit 1;; esac; \
}; \
_check_managed_marker() { \
	local d="$$1" role="$$2"; \
	_check_safe_reg_file "$$d/.uart_dv_managed"; \
	printf '%s\n' "$$role" | cmp -s - "$$d/.uart_dv_managed" || { echo "Error: .uart_dv_managed role mismatch in $$d (expected $$role)" >&2; exit 1; }; \
}; \
_check_dir_creatable_or_managed() { \
	local d="$$1" role="$$2"; \
	if [ -e "$$d" ] || [ -L "$$d" ]; then \
		_check_safe_existing_dir "$$d"; \
		if [ -e "$$d/.uart_dv_managed" ] || [ -L "$$d/.uart_dv_managed" ]; then \
			_check_managed_marker "$$d" "$$role"; \
		elif [ -n "$$(ls -A -- "$$d")" ]; then \
			echo "Error: refusing to manage pre-existing non-empty directory without .uart_dv_managed: $$d" >&2; exit 1; \
		fi; \
	fi; \
}; \
_ensure_managed_dir() { \
	local d="$$1" role="$$2"; \
	_check_managed_dir "$$d"; \
	_check_dir_creatable_or_managed "$$d" "$$role"; \
	mkdir -p -m 0700 -- "$$d"; \
	_check_managed_dir "$$d"; \
	_check_dir_creatable_or_managed "$$d" "$$role"; \
	rm -f -- "$$d/.uart_dv_managed"; \
	printf '%s\n' "$$role" > "$$d/.uart_dv_managed"; \
}; \
_mdirs=("$$BUILD_DIR" "$$COV_DIR" "$$COV_REPORT_DIR" "$$RUN_DIR"); \
for (( _i = 0; _i < $${#_mdirs[@]}; _i++ )); do \
	for (( _j = _i + 1; _j < $${#_mdirs[@]}; _j++ )); do \
		_check_paths_disjoint "$${_mdirs[_i]}" "$${_mdirs[_j]}"; \
	done; \
done; \
if [ -n "$$REG_DIR" ]; then \
	for _d in "$$BUILD_DIR" "$$COV_DIR" "$$COV_REPORT_DIR"; do \
		if [ "$$_d" = "$$REG_DIR" ]; then \
			echo "Error: managed output directory cannot equal REG_DIR: $$_d" >&2; exit 1; \
		fi; \
		case "$$REG_DIR" in "$$_d"/*) echo "Error: REG_DIR ($$REG_DIR) cannot be nested inside $$_d" >&2; exit 1;; esac; \
	done; \
fi; \
for _d in "$$REG_DIR" "$$BUILD_DIR" "$$COV_DIR" "$$COV_REPORT_DIR" "$$RUN_DIR"; do \
	[ -z "$$_d" ] && continue; \
	_check_managed_dir "$$_d"; \
done
endef

clean:
	@$(_SAFE_ENV_PRELUDE); \
	_clean_dirs=("$$BUILD_DIR" "$$COV_DIR" "$$COV_REPORT_DIR"); \
	_clean_roles=(build cov_db cov_report); \
	for (( _i = 0; _i < $${#_clean_dirs[@]}; _i++ )); do \
		d="$${_clean_dirs[_i]}"; \
		role="$${_clean_roles[_i]}"; \
		if [ -e "$$d" ] || [ -L "$$d" ]; then \
			_check_safe_existing_dir "$$d"; \
			_check_managed_marker "$$d" "$$role"; \
			rm -rf -- "$$d"; \
		fi; \
	done; \
	shopt -s nullglob; \
	for r in "$${RUN_BASE_DIR}"*.run_*; do \
		base=$${r##*/}; \
		if [[ "$$base" =~ $$_RUN_DIR_RE ]] && [ -d "$$r" ] && [ ! -L "$$r" ] && [ -O "$$r" ] && [ -f "$$r/.uart_dv_managed" ] && [ ! -L "$$r/.uart_dv_managed" ] && [ -O "$$r/.uart_dv_managed" ] && printf '%s\n' "run" | cmp -s - "$$r/.uart_dv_managed"; then \
			_check_mode_private "$$r"; \
			_check_mode_private "$$r/.uart_dv_managed"; \
			rm -rf -- "$$r"; \
		fi; \
	done

# Target: Compile ONCE into $(BUILD_DIR)/simv
compile:
	@$(_SAFE_ENV_PRELUDE); \
	_check_vf_entries "$$_UART_VF_FILE"; \
	_ensure_managed_dir "$$BUILD_DIR" build; \
	rm -f -- "$$BUILD_DIR/.waves_enabled" "$$BUILD_DIR/.cov_enabled" "$$BUILD_DIR/.build_provenance" "$$BUILD_DIR/compile.log" "$$BUILD_DIR/simv"; \
	rm -rf -- "$$BUILD_DIR/simv.daidir"; \
	cov_build_args=(); \
	if [ -n "$$VCS_COV_ENABLED" ]; then \
		_check_dir_creatable_or_managed "$$COV_DIR" cov_db; \
		cov_build_args=(-lca -cm line+cond+fsm+tgl+branch+assert -cm_hier "$$VCS_COV_HIER_FILES" -cm_common_hier -cm_line contassign -cm_tgl mda+structarr+portsonly -cm_cond for -cm_report noinitial -cm_seqnoconst -diag noconst -cm_glitch 0 +warn=noVCM-OPTIGN -cm_dir "$$COV_DIR"); \
		if [ -n "$$VCS_COV_FSM_FILE" ]; then cov_build_args+=(-cm_fsmresetfilter "$$VCS_COV_FSM_FILE"); fi; \
	fi; \
	rc=0; \
	( cd -P -- "$$BUILD_DIR" && \
	  vcs -licqueue $(VCS_DEBUG) $${cov_build_args[@]+"$${cov_build_args[@]}"} \
		-sverilog -full64 -ntb_opts uvm-1.2 \
		+define+SIMULATION +define+INC_ASSERT +define+CLP_ASSERT_ON \
		+define+UVM +define+UVM_NO_DEPRECATED +define+UVM_REGEX_NO_DPI \
		+define+UVM_REG_ADDR_WIDTH=32 +define+UVM_REG_DATA_WIDTH=32 +define+UVM_REG_BYTENABLE_WIDTH=4 \
		+define+DUT_HIER=tb.dut -assert svaext -assert dbgopt \
		-timescale=1ns/1ps -notice \
		-top tb -f "$$_UART_VF_FILE" \
		-o simv -l compile.log ) || rc=$$?; \
	_mark_cov_db_dir; \
	if [ "$$rc" -ne 0 ]; then exit "$$rc"; fi; \
	if [ -n "$(VCS_DEBUG)" ]; then : > "$$BUILD_DIR/.waves_enabled"; fi; \
	if [ -n "$$VCS_COV_ENABLED" ]; then : > "$$BUILD_DIR/.cov_enabled"; fi; \
	_emit_build_provenance > "$$BUILD_DIR/.build_provenance"

# Target: Run a sequence using pre-compiled simv (fails closed with non-zero exit code on any UVM/SVA/VCS error; zero retries)
run:
	@+$(_SAFE_ENV_PRELUDE); \
	for _mf in "$$BUILD_DIR/simv" "$$BUILD_DIR/.waves_enabled" "$$BUILD_DIR/.cov_enabled" "$$BUILD_DIR/.build_provenance"; do \
		if [ -e "$$_mf" ] || [ -L "$$_mf" ]; then _check_safe_reg_file "$$_mf"; fi; \
	done; \
	if [ -e "$$BUILD_DIR/simv.daidir" ] || [ -L "$$BUILD_DIR/simv.daidir" ]; then \
		_check_safe_existing_dir "$$BUILD_DIR/simv.daidir"; \
	fi; \
	if [ ! -f "$$BUILD_DIR/simv" ] || \
	   [ ! -f "$$BUILD_DIR/.build_provenance" ] || \
	   ! _emit_build_provenance | cmp -s - "$$BUILD_DIR/.build_provenance" || \
	   ( [ -n "$(VCS_DEBUG)" ] && [ ! -f "$$BUILD_DIR/.waves_enabled" ] ) || \
	   ( [ -z "$(VCS_DEBUG)" ] && [ -f "$$BUILD_DIR/.waves_enabled" ] ) || \
	   ( [ -n "$$VCS_COV_ENABLED" ] && [ ! -f "$$BUILD_DIR/.cov_enabled" ] ) || \
	   ( [ -z "$$VCS_COV_ENABLED" ] && [ -f "$$BUILD_DIR/.cov_enabled" ] ); then \
		echo "Compiling $$BUILD_DIR/simv with requested debug/coverage flags..."; \
		"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" compile $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,); \
	fi; \
	_check_safe_existing_dir "$$BUILD_DIR"; \
	_check_managed_marker "$$BUILD_DIR" build; \
	_check_safe_reg_file "$$BUILD_DIR/simv"; \
	_check_safe_existing_dir "$$BUILD_DIR/simv.daidir"; \
	build_abs=$$(cd -P -- "$$BUILD_DIR" && pwd -P); \
	_ensure_managed_dir "$$RUN_DIR" run; \
	cd -P -- "$$RUN_DIR"; \
	rm -f -- vcs.log dump.fsdb; \
	for _lnk in simv simv.daidir; do \
		if [ -e "$$_lnk" ] && [ ! -L "$$_lnk" ]; then \
			echo "Error: refusing to replace non-symlink path in run directory: $$RUN_DIR/$$_lnk" >&2; exit 1; \
		fi; \
	done; \
	ln -sfn -- "$$build_abs/simv" simv; \
	ln -sfn -- "$$build_abs/simv.daidir" simv.daidir; \
	cov_run_args=(); \
	if [ -n "$$VCS_COV_ENABLED" ]; then \
		_check_dir_creatable_or_managed "$$COV_DIR" cov_db; \
		cov_run_args=(-lca -cm line+cond+fsm+tgl+branch+assert -cm_dir "$$COV_DIR" -cm_name "$$CM_TEST_NAME" +en_cov=1); \
	fi; \
	set -f; \
	IFS=$$' \t' read -r -a extra_args_arr <<< "$$EXTRA_ARGS"; \
	IFS=$$' \t' read -r -a args_arr <<< "$$ARGS"; \
	rc=0; \
	./simv -licqueue +cdc_instrumentation_enabled=1 $(VCS_RUN_WAVES) \
		$${extra_args_arr[@]+"$${extra_args_arr[@]}"} $${args_arr[@]+"$${args_arr[@]}"} \
		-l vcs.log "+UVM_TESTNAME=$$TEST" "+UVM_TEST_SEQ=$$SEQ" \
		$${SEED_ARG:+"$$SEED_ARG"} $${cov_run_args[@]+"$${cov_run_args[@]}"} || rc=$$?; \
	_mark_cov_db_dir; \
	if [ "$$rc" -ne 0 ]; then exit "$$rc"; fi; \
	grep -Eq "^TEST PASSED CHECKS$$" vcs.log; \
	! grep -Eq "^TEST FAILED( CHECKS)?$$" vcs.log; \
	! grep -Eq "^[[:space:]]*Offending '" vcs.log; \
	! grep -Eq "^(Error|Fatal)[:[-]" vcs.log; \
	! grep -Eq "Assertion .* failed" vcs.log; \
	grep -Eq "^UVM_ERROR :[[:space:]]*0$$" vcs.log; \
	grep -Eq "^UVM_FATAL :[[:space:]]*0$$" vcs.log

cov_report:
	@$(_SAFE_ENV_PRELUDE); \
	_check_safe_existing_dir "$$COV_DIR"; \
	_check_managed_marker "$$COV_DIR" cov_db; \
	echo "Generating coverage report with urg from $$COV_DIR..."; \
	_ensure_managed_dir "$$COV_REPORT_DIR" cov_report; \
	urg -lca -full64 +urg+lic+wait -dir "$$COV_DIR" -format both -report "$$COV_REPORT_DIR" -show tests -elfile "$$_UART_COV_EXCL"; \
	echo "Coverage report generated at $$COV_REPORT_DIR/dashboard.html and $$COV_REPORT_DIR/hierarchy.txt"

# Backward-compatibility target: Compile and run together (enables WAVES=1 by default so `make verdi` works directly)
vcs:
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" compile $(_SUBMAKE_COMMON_ARGS) WAVES="$${WAVES:-1}" $(if $(filter 1,$(COV)),COV=1,)
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) WAVES="$${WAVES:-1}" TEST="$$TEST" SEQ="$$SEQ" RUN_NAME="$$RUN_NAME" SEED="$$SEED" EXTRA_ARGS="$$EXTRA_ARGS" ARGS="$$ARGS" $(if $(filter 1,$(COV)),COV=1,)

# Quick self-checking smoke & CSR regression target (compiles once, verifies PASS on each run)
smoke: compile
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,) TEST=uart_base_test SEQ=uart_smoke_vseq RUN_NAME=uart_smoke_vseq SEED=1 EXTRA_ARGS= ARGS=
	grep -Eq "^TEST PASSED CHECKS$$" "$${RUN_BASE_DIR}1.run_uart_smoke_vseq/vcs.log"
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,) TEST=uart_base_test SEQ=uart_axi_toggle_vseq RUN_NAME=uart_axi_toggle_vseq SEED=1 EXTRA_ARGS= ARGS=
	grep -Eq "^TEST PASSED CHECKS$$" "$${RUN_BASE_DIR}1.run_uart_axi_toggle_vseq/vcs.log"
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,) TEST=uart_base_test SEQ=uart_sec_cm_vseq RUN_NAME=uart_sec_cm_vseq SEED=1 EXTRA_ARGS= ARGS=
	grep -Eq "^TEST PASSED CHECKS$$" "$${RUN_BASE_DIR}1.run_uart_sec_cm_vseq/vcs.log"
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,) TEST=uart_base_test SEQ=uart_common_vseq RUN_NAME=uart_csr_hw_reset SEED=1 EXTRA_ARGS='+en_scb=0 +csr_hw_reset' ARGS=
	grep -Eq "^TEST PASSED CHECKS$$" "$${RUN_BASE_DIR}1.run_uart_csr_hw_reset/vcs.log"
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,) TEST=uart_base_test SEQ=uart_common_vseq RUN_NAME=uart_csr_rw SEED=1 EXTRA_ARGS='+en_scb=0 +csr_rw' ARGS=
	grep -Eq "^TEST PASSED CHECKS$$" "$${RUN_BASE_DIR}1.run_uart_csr_rw/vcs.log"
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,) TEST=uart_base_test SEQ=uart_common_vseq RUN_NAME=uart_csr_mem_rw_with_rand_reset SEED=1 EXTRA_ARGS='+en_scb=0 +run_csr_mem_rw_with_rand_reset +test_timeout_ns=10000000000' ARGS=
	grep -Eq "^TEST PASSED CHECKS$$" "$${RUN_BASE_DIR}1.run_uart_csr_mem_rw_with_rand_reset/vcs.log"
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,) TEST=uart_base_test SEQ=uart_common_vseq RUN_NAME=uart_csr_mem_rw_with_rand_reset SEED=2 EXTRA_ARGS='+en_scb=0 +run_csr_mem_rw_with_rand_reset +test_timeout_ns=10000000000' ARGS=
	grep -Eq "^TEST PASSED CHECKS$$" "$${RUN_BASE_DIR}2.run_uart_csr_mem_rw_with_rand_reset/vcs.log"
	+"$$_MAKE_BIN" -f "$$_MAKEFILE_PATH" run $(_SUBMAKE_COMMON_ARGS) $(if $(VCS_DEBUG),WAVES=1,) $(if $(filter 1,$(COV)),COV=1,) TEST=uart_base_test SEQ=uart_common_vseq RUN_NAME=uart_intr_test SEED=1 EXTRA_ARGS='+run_intr_test' ARGS=
	grep -Eq "^TEST PASSED CHECKS$$" "$${RUN_BASE_DIR}1.run_uart_intr_test/vcs.log"
	@echo "UART smoke & CSR regression passed!"

verdi:
	@$(_SAFE_ENV_PRELUDE); \
	latest_run=""; latest_mtime=-1; \
	shopt -s nullglob; \
	for r in "$${RUN_BASE_DIR}"*.run_*; do \
		base=$${r##*/}; \
		[[ "$$base" =~ $$_RUN_DIR_RE ]] || continue; \
		mtime=$$(stat -c '%Y' -- "$$r" 2>/dev/null || echo 0); \
		if (( mtime > latest_mtime )); then \
			latest_mtime=$$mtime; \
			latest_run="$$r"; \
		fi; \
	done; \
	if [ -z "$$latest_run" ]; then \
		echo "No run directory found!"; \
		exit 0; \
	fi; \
	_check_safe_existing_dir "$$latest_run"; \
	_check_managed_marker "$$latest_run" run; \
	_check_safe_existing_dir "$$BUILD_DIR"; \
	_check_managed_marker "$$BUILD_DIR" build; \
	if [ -e "$$latest_run/dump.fsdb" ] || [ -L "$$latest_run/dump.fsdb" ]; then \
		_check_safe_reg_file "$$latest_run/dump.fsdb"; \
	fi; \
	daidir_real=$$(realpath -e -- "$$latest_run/simv.daidir"); \
	expected_daidir=$$(realpath -m -- "$$BUILD_DIR/simv.daidir"); \
	[ "$$daidir_real" = "$$expected_daidir" ] || { echo "Error: simv.daidir resolves outside expected BUILD_DIR: $$daidir_real" >&2; exit 1; }; \
	_check_safe_existing_dir "$$daidir_real"; \
	echo "Opening Verdi for $$latest_run..."; \
	verdi -dbdir "$$daidir_real" -ssf "$$latest_run/dump.fsdb" &
