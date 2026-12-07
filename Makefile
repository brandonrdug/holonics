# The library and its programs (docs/NETWORK.md). Every module is a directory of src/ holding its header, its C and its card kernels;
# every program in programs/ is linked against all of them. Nothing is installed and nothing outside build/ is written.
#
#   make              the programs; every warning an error, an implicit narrowing or change of sign among them
#   make check        the lines held three ways: the reference arithmetic, the programs, the programs under the sanitizers; and the
#                     card's kernels compiled, where nvcc stands
#   make card         the card's kernels, one PTX image a module (build/card/<module>.ptx), which the driver compiles for its card
#   make check-card   the programs' lines with their card steps run on the card, which must be the same lines
#   make clean        removes build/

CC        := cc
NVCC      := $(or $(shell command -v nvcc 2>/dev/null),$(wildcard /opt/cuda/bin/nvcc))
CARD_ARCH := compute_89
WARN      := -Wall -Wextra -Werror -Wconversion -Wsign-conversion
CFLAGS    := -std=c11 -O2 $(WARN) -Isrc
SANITIZE  := -std=c11 -O1 -g $(WARN) -Isrc -fsanitize=address,undefined -fno-sanitize-recover=all
LDLIBS    := -ldl

LIB      := $(wildcard src/*/*.c)
HEADERS  := $(wildcard src/*/*.h)
KERNELS  := $(wildcard src/*/*.cu)
IMAGES   := $(addprefix build/card/,$(notdir $(KERNELS:.cu=.ptx)))
PROGRAMS := experiments numbers

vpath %.cu $(sort $(dir $(KERNELS)))

all: $(PROGRAMS:%=build/%)

build/%: programs/%.c $(LIB) $(HEADERS)
	@mkdir -p build
	$(CC) $(CFLAGS) -o $@ $< $(LIB) $(LDLIBS)

build/sanitized/%: programs/%.c $(LIB) $(HEADERS)
	@mkdir -p build/sanitized
	$(CC) $(SANITIZE) -o $@ $< $(LIB) $(LDLIBS)

build/card/%.ptx: %.cu $(HEADERS)
	@mkdir -p build/card
	$(NVCC) -ptx -arch=$(CARD_ARCH) -Isrc -Werror all-warnings -o $@ $<

card: $(IMAGES)

check: $(PROGRAMS:%=build/%) $(PROGRAMS:%=build/sanitized/%) $(if $(NVCC),card)
	python3 reference/derive.py | diff - reference/OUTCOMES.txt
	build/experiments | diff - reference/OUTCOMES.txt
	build/sanitized/experiments | diff - reference/OUTCOMES.txt
	python3 reference/numbers.py | diff - reference/NUMBERS.txt
	build/numbers | diff - reference/NUMBERS.txt
	build/sanitized/numbers | diff - reference/NUMBERS.txt

check-card: build/numbers card
	build/numbers card | diff - reference/NUMBERS.txt

clean:
	rm -rf build

.PHONY: all card check check-card clean
