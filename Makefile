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
PROGRAMS := numbers simplex waves holarchy hold rings transport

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
	python3 -I reference/holarchy.py | diff - reference/HOLARCHY.txt
	build/holarchy | diff - reference/HOLARCHY.txt
	build/holarchy card=here | diff - reference/HOLARCHY.txt
	build/sanitized/holarchy | diff - reference/HOLARCHY.txt
	python3 -I reference/hold.py | diff - reference/HOLD.txt
	build/hold | diff - reference/HOLD.txt
	build/hold card=here | diff - reference/HOLD.txt
	build/sanitized/hold | diff - reference/HOLD.txt
	python3 -I reference/rings.py | diff - reference/RINGS.txt
	build/rings | diff - reference/RINGS.txt
	build/sanitized/rings | diff - reference/RINGS.txt
	build/rings card=here | diff - reference/RINGS.txt
	python3 -I reference/transport.py | diff - reference/TRANSPORT.txt
	build/transport card=here | diff - reference/TRANSPORT.txt
	build/sanitized/transport | diff - reference/TRANSPORT.txt
	python3 tools/test_transport.py build/sanitized/transport

check-card: build/numbers build/simplex build/hold build/holarchy build/rings build/transport card
	build/numbers card | diff - reference/NUMBERS.txt
	build/simplex card | diff - reference/SIMPLEX.txt
	build/hold card | diff - reference/HOLD.txt
	build/holarchy card | diff - reference/HOLARCHY.txt
	build/rings card | diff - reference/RINGS.txt
	build/transport card | diff - reference/TRANSPORT.txt
	python3 tools/test_transport.py build/transport card

clean:
	rm -rf build

.PHONY: all card check check-card clean
