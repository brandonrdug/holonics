# The library and its programs (docs/NETWORK.md). Every module is a directory of src/ holding its header, its C and its card kernels
# (<module>.card.c), all C23, which clang builds for both media; every program in programs/ is linked against the library.
#
#   make              the programs; every warning an error, an implicit narrowing or change of sign among them
#   make check        the lines held three ways: the reference arithmetic, the programs, the programs under the sanitizers; with
#                     the step's phases split over every core, plain and under the thread sanitizer, and over twelve
#                     threads however many cores there are, so some are given no part of a phase; the card's kernels compiled,
#                     and run with the processor standing in for the card (each module's .card.c is built for both media);
#                     and with every network gone to a store on the drive and back after each pile, symbol and frame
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
PROGRAMS := experiments numbers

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

check: $(PROGRAMS:%=build/%) $(PROGRAMS:%=build/sanitized/%) build/threaded/experiments card
	python3 reference/derive.py | diff - reference/OUTCOMES.txt
	python3 reference/derive.py regions | diff - reference/OUTCOMES.txt
	python3 reference/derive.py width | diff - reference/WIDTH.txt
	python3 reference/derive.py wide | diff - reference/WIDE.txt
	python3 reference/derive.py return | diff - reference/RETURN.txt
	python3 reference/derive.py kept | diff - reference/KEPT.txt
	python3 reference/derive.py places | diff - reference/PLACES.txt
	python3 reference/derive.py pieces | diff - reference/PIECES.txt
	grep 'kept=back' reference/KEPT.txt > build/kept.txt
	build/experiments | diff - reference/OUTCOMES.txt
	build/sanitized/experiments | diff - reference/OUTCOMES.txt
	build/experiments wide | diff - reference/WIDE.txt
	build/sanitized/experiments wide | diff - reference/WIDE.txt
	build/experiments return | diff - reference/RETURN.txt
	build/sanitized/experiments return | diff - reference/RETURN.txt
	build/experiments kept | diff - build/kept.txt
	build/sanitized/experiments kept | diff - build/kept.txt
	build/experiments places | diff - reference/PLACES.txt
	build/sanitized/experiments places | diff - reference/PLACES.txt
	build/experiments pieces | diff - reference/PIECES.txt
	build/sanitized/experiments pieces | diff - reference/PIECES.txt
	build/experiments regions | diff - reference/OUTCOMES.txt
	build/experiments regions wide | diff - reference/WIDE.txt
	build/experiments widths | diff - reference/WIDTH.txt
	build/sanitized/experiments widths | diff - reference/WIDTH.txt
	python3 reference/derive.py scale | diff - reference/SCALE.txt
	build/experiments scale | diff - reference/SCALE.txt
	build/sanitized/experiments scale | diff - reference/SCALE.txt
	build/experiments cores | diff - reference/OUTCOMES.txt
	build/experiments cores wide | diff - reference/WIDE.txt
	build/experiments cores scale | diff - reference/SCALE.txt
	build/threaded/experiments cores | diff - reference/OUTCOMES.txt
	build/threaded/experiments cores wide | diff - reference/WIDE.txt
	build/threaded/experiments cores widths | diff - reference/WIDTH.txt
	build/threaded/experiments cores scale | diff - reference/SCALE.txt
	build/sanitized/experiments cores=12 wide | diff - reference/WIDE.txt
	build/threaded/experiments cores=12 wide | diff - reference/WIDE.txt
	build/experiments cores=12 scale | diff - reference/SCALE.txt
	build/experiments card=here | diff - reference/OUTCOMES.txt
	build/sanitized/experiments card=here | diff - reference/OUTCOMES.txt
	build/experiments card=here wide | diff - reference/WIDE.txt
	build/sanitized/experiments card=here wide | diff - reference/WIDE.txt
	build/experiments card=here return | diff - reference/RETURN.txt
	build/experiments card=here kept | diff - build/kept.txt
	build/experiments card=here places | diff - reference/PLACES.txt
	build/sanitized/experiments card=here places | diff - reference/PLACES.txt
	build/experiments card=here pieces | diff - reference/PIECES.txt
	build/sanitized/experiments card=here pieces | diff - reference/PIECES.txt
	build/experiments card=here widths | diff - reference/WIDTH.txt
	build/experiments card=here scale | diff - reference/SCALE.txt
	build/threaded/experiments cores card=here wide | diff - reference/WIDE.txt
	@mkdir -p build/trip
	build/experiments trip=build/trip | diff - reference/OUTCOMES.txt
	build/sanitized/experiments trip=build/trip | diff - reference/OUTCOMES.txt
	build/experiments trip=build/trip wide | diff - reference/WIDE.txt
	build/sanitized/experiments cores=12 trip=build/trip wide | diff - reference/WIDE.txt
	build/threaded/experiments cores trip=build/trip wide | diff - reference/WIDE.txt
	build/sanitized/experiments card=here trip=build/trip | diff - reference/OUTCOMES.txt
	python3 reference/derive.py carriers | diff - reference/CARRIERS.txt
	build/experiments carriers | diff - reference/CARRIERS.txt
	build/sanitized/experiments carriers | diff - reference/CARRIERS.txt
	python3 reference/numbers.py | diff - reference/NUMBERS.txt
	build/numbers | diff - reference/NUMBERS.txt
	build/sanitized/numbers | diff - reference/NUMBERS.txt

check-card: build/numbers build/experiments card
	build/numbers card | diff - reference/NUMBERS.txt
	build/experiments card | diff - reference/OUTCOMES.txt
	build/experiments card wide | diff - reference/WIDE.txt
	build/experiments card return | diff - reference/RETURN.txt
	@mkdir -p build && grep 'kept=back' reference/KEPT.txt > build/kept.txt
	build/experiments card kept | diff - build/kept.txt
	build/experiments card places | diff - reference/PLACES.txt
	build/experiments card pieces | diff - reference/PIECES.txt
	build/experiments card widths | diff - reference/WIDTH.txt
	build/experiments card scale | diff - reference/SCALE.txt
	build/experiments card carriers | diff - reference/CARRIERS.txt
	build/experiments cores card wide | diff - reference/WIDE.txt
	@mkdir -p build/trip
	build/experiments card trip=build/trip wide | diff - reference/WIDE.txt

clean:
	rm -rf build

.PHONY: all card check check-card clean
