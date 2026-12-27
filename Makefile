# The library and its programs (docs/NETWORK.md). Every module is a directory of src/ holding its header, its C and its card kernels
# (<module>.card.c), all C23, which clang builds for both media; every program in programs/ is linked against the library and the
# panel's questions (programs/panel.c), the instrument that measures her.
#
#   make              the programs; every warning an error, an implicit narrowing or change of sign among them
#   make check        the lines held three ways: the reference arithmetic, the programs, the programs under the sanitizers; with the
#                     medium's face sweep run with the processor standing
#                     in for the card (each module's .card.c is built for both media). Athena's persistence line (reference/
#                     ATHENA.txt) is an equality of her own states, which no reference can derive: the program and the sanitized
#                     program hold it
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
PROGRAMS := numbers simplex waves holarchy hold rings transport athena face_read
PANEL    := programs/panel.c programs/panel.h

vpath %.card.c $(sort $(dir $(KERNELS)))

all: $(PROGRAMS:%=build/%) build/athena_marks build/athena_placement

# Exterior measurements on the emitted bytes. Never linked into a learner.
build/athena_marks: tools/athena_marks.c
	@mkdir -p build
	$(CC) $(CFLAGS) $< -o $@

# Exterior scheduling from lengths alone.
build/athena_placement: tools/athena_placement.c
	@mkdir -p build
	$(CC) $(CFLAGS) $< -o $@

build/%: programs/%.c $(LIB) $(HEADERS) $(PANEL)
	@mkdir -p build
	$(CC) $(CFLAGS) -o $@ $< $(LIB) programs/panel.c $(LDLIBS)

build/sanitized/%: programs/%.c $(LIB) $(HEADERS) $(PANEL)
	@mkdir -p build/sanitized
	$(CC) $(SANITIZE) -o $@ $< $(LIB) programs/panel.c $(LDLIBS)

build/threaded/%: programs/%.c $(LIB) $(HEADERS) $(PANEL)
	@mkdir -p build/threaded
	$(CC) $(THREADED) -o $@ $< $(LIB) programs/panel.c $(LDLIBS)

build/card/%.ptx: %.card.c $(HEADERS)
	@mkdir -p build/card
	$(CC) $(CARDFLAGS) -S -o $@ $<

card: $(IMAGES)

check: $(PROGRAMS:%=build/%) $(PROGRAMS:%=build/sanitized/%) card build/athena_marks build/athena_placement
	python3 -I reference/numbers.py | diff - reference/NUMBERS.txt
	build/numbers | diff - reference/NUMBERS.txt
	build/sanitized/numbers | diff - reference/NUMBERS.txt
	python3 -I reference/simplex.py | diff - reference/SIMPLEX.txt
	build/simplex | diff - reference/SIMPLEX.txt
	build/sanitized/simplex | diff - reference/SIMPLEX.txt
	build/face_read check
	build/sanitized/face_read check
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
	build/athena check card=here | diff - reference/ATHENA.txt
	build/sanitized/athena check card=here | diff - reference/ATHENA.txt
	python3 -I reference/transport.py | diff - reference/TRANSPORT.txt
	build/transport card=here | diff - reference/TRANSPORT.txt
	build/sanitized/transport | diff - reference/TRANSPORT.txt
	python3 tools/test_transport.py build/sanitized/transport
	python3 tools/obligation_check.py

check-card: build/numbers build/simplex build/hold build/holarchy build/rings build/transport build/athena build/face_read card
	build/numbers card | diff - reference/NUMBERS.txt
	build/simplex card | diff - reference/SIMPLEX.txt
	build/hold card | diff - reference/HOLD.txt
	build/holarchy card | diff - reference/HOLARCHY.txt
	build/rings card | diff - reference/RINGS.txt
	build/transport card | diff - reference/TRANSPORT.txt
	build/athena check card | diff - reference/ATHENA.txt
	build/face_read check card
	python3 tools/test_transport.py build/transport card

clean:
	rm -rf build

.PHONY: all card check check-card clean
