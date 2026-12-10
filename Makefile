# The library and its programs (docs/NETWORK.md). Every module is a directory of src/ holding its header, its C and its card kernels
# (<module>.card.c), all C23, which clang builds for both media; every program in programs/ is linked against the library.
#
#   make              the programs; every warning an error, an implicit narrowing or change of sign among them
#   make check        the lines held three ways: the reference arithmetic, the programs, the programs under the sanitizers; with the
#                     medium's face sweep run with the processor standing
#                     in for the card (each module's .card.c is built for both media)
#   make card         the card's kernels, one PTX image a module (build/card/<module>.ptx), which the driver compiles for its card
#   make check-card   the programs' lines with their card steps run on the card, which must be the same lines
#   make clean        removes build/

CC        := clang
CARD_ARCH := sm_89
WARN      := -Wall -Wextra -Werror -Wconversion -Wsign-conversion
CFLAGS    := -std=c23 -O2 $(WARN) -Isrc
SANITIZE  := -std=c23 -O1 -g $(WARN) -Isrc -fsanitize=address,undefined -fno-sanitize-recover=all
THREADED  := -std=c23 -O1 -g $(WARN) -Isrc -fsanitize=thread
CARDFLAGS := -std=c23 -O2 $(WARN) -Isrc -ffreestanding --target=nvptx64-nvidia-cuda -march=$(CARD_ARCH)
LDLIBS    := -ldl -pthread

KERNELS  := $(wildcard src/*/*.card.c)
LIB      := $(wildcard src/*/*.c)
HEADERS  := $(wildcard src/*/*.h)
IMAGES   := $(addprefix build/card/,$(notdir $(KERNELS:.card.c=.ptx)))
PROGRAMS := numbers simplex waves wave holon tower

vpath %.card.c $(sort $(dir $(KERNELS)))

all: $(PROGRAMS:%=build/%)

build/%: programs/%.c $(LIB) $(HEADERS)
	@mkdir -p build
	$(CC) $(CFLAGS) -o $@ $< $(LIB) $(LDLIBS)

build/sanitized/%: programs/%.c $(LIB) $(HEADERS)
	@mkdir -p build/sanitized
	$(CC) $(SANITIZE) -o $@ $< $(LIB) $(LDLIBS)

build/threaded/%: programs/%.c $(LIB) $(HEADERS)
	@mkdir -p build/threaded
	$(CC) $(THREADED) -o $@ $< $(LIB) $(LDLIBS)

build/card/%.ptx: %.card.c $(HEADERS)
	@mkdir -p build/card
	$(CC) $(CARDFLAGS) -S -o $@ $<

card: $(IMAGES)

check: $(PROGRAMS:%=build/%) $(PROGRAMS:%=build/sanitized/%) card
	python3 -I reference/numbers.py | diff - reference/NUMBERS.txt
	build/numbers | diff - reference/NUMBERS.txt
	build/sanitized/numbers | diff - reference/NUMBERS.txt
	python3 -I reference/simplex.py | diff - reference/SIMPLEX.txt
	build/simplex | diff - reference/SIMPLEX.txt
	build/sanitized/simplex | diff - reference/SIMPLEX.txt
	build/simplex card=here | diff - reference/SIMPLEX.txt
	build/sanitized/simplex card=here | diff - reference/SIMPLEX.txt
	python3 -I reference/wave.py | diff - reference/WAVE.txt
	build/wave | diff - reference/WAVE.txt
	build/sanitized/wave | diff - reference/WAVE.txt
	build/wave card=here | diff - reference/WAVE.txt
	build/sanitized/wave card=here | diff - reference/WAVE.txt
	python3 -I reference/holon.py | diff - reference/HOLON.txt
	build/holon | diff - reference/HOLON.txt
	build/sanitized/holon | diff - reference/HOLON.txt
	build/holon card=here | diff - reference/HOLON.txt
	build/sanitized/holon card=here | diff - reference/HOLON.txt
	python3 -I reference/tower.py | diff - reference/TOWER.txt
	build/tower | diff - reference/TOWER.txt
	build/sanitized/tower | diff - reference/TOWER.txt
	build/tower card=here | diff - reference/TOWER.txt
	build/sanitized/tower card=here | diff - reference/TOWER.txt

check-card: build/numbers build/simplex build/wave build/holon build/tower card
	build/numbers card | diff - reference/NUMBERS.txt
	build/simplex card | diff - reference/SIMPLEX.txt
	build/wave card | diff - reference/WAVE.txt
	build/holon card | diff - reference/HOLON.txt
	build/tower card | diff - reference/TOWER.txt

clean:
	rm -rf build

.PHONY: all card check check-card clean
