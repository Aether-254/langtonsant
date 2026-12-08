# ---------------------------------------------------------------------------
#  Langton's Ant GPU explorer -- build rules
#
#  make                 # GPU build for RTX 5090 (sm_120, CUDA 12.8)
#  make cpu             # host-only build (same core, no GPU needed)
#  make self-test       # build + run the reference / cross-check suite
#  make run             # build + a small exhaustive two-black-cell scan
#  make clean
#
#  Overridable knobs:
#    NVCC=nvcc  ARCH=sm_120  NVFLAGS="..."  CXX=g++  CXXFLAGS="..."
#  Examples:
#    make ARCH=sm_90                      # Hopper / older toolkits (12.0+)
#    make NVFLAGS="-O3 -std=c++20 -arch=sm_120 -lineinfo -Xptxas -dlcm=cg"
# ---------------------------------------------------------------------------

NVCC     ?= nvcc
CXX      ?= c++
ARCH     ?= sm_120
TARGET   ?= ant_gpu
CPUTARGET?= ant_cpu

NVFLAGS  ?= -O3 -std=c++20 -arch=$(ARCH) -lineinfo -Xptxas -O3
CXXFLAGS ?= -O3 -std=c++20 -DANT_CPU_ONLY -Wall -Wextra -Wno-unused-parameter

.PHONY: all cpu self-test run clean help
all: $(TARGET)

# ---- GPU build -------------------------------------------------------------
# `nvcc -O3 -arch=sm_120 ant_gpu.cu -o ant_gpu`, plus -std=c++20 and -lineinfo.
$(TARGET): ant_gpu.cu
	$(NVCC) $(NVFLAGS) $< -o $@
	@echo "built $@ for $(ARCH)"

# ---- CPU build (no CUDA toolkit required) ---------------------------------
cpu: $(CPUTARGET)
$(CPUTARGET): ant_gpu.cu
	$(CXX) $(CXXFLAGS) $< -o $@
	@echo "built $@ (host-only; use --cpu for scans)"

# ---- checks ---------------------------------------------------------------
self-test: $(TARGET)
	./$(TARGET) --self-test

cpu-self-test: $(CPUTARGET)
	./$(CPUTARGET) --self-test

# A fast sanity scan: all two-black-cell states with cells in [-4,4]^2.
run: $(TARGET)
	./$(TARGET) --radius 4 --black-cells 2 --board-bits 512 --max-steps 200000

clean:
	rm -f $(TARGET) $(CPUTARGET) *.o

help:
	@sed -n '1,22p' Makefile
