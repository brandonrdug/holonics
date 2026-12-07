# The library and its programs (docs/NETWORK.md). Every module is a directory of src/ holding its header and its C; every program
# in programs/ is linked against all of them. Nothing is installed and nothing outside build/ is written.
#
#   make            the programs, every warning an error
#   make check      the outcomes held three ways: the reference arithmetic, the programs, the programs under the sanitizers
#   make clean      removes build/

CC      := cc
CFLAGS  := -std=c11 -O2 -Wall -Wextra -Werror -Isrc
SANITIZE := -std=c11 -O1 -g -Wall -Wextra -Werror -Isrc -fsanitize=address,undefined -fno-sanitize-recover=all

LIB      := $(wildcard src/*/*.c)
HEADERS  := $(wildcard src/*/*.h)
PROGRAMS := experiments

all: $(PROGRAMS:%=build/%)

build/%: programs/%.c $(LIB) $(HEADERS)
	@mkdir -p build
	$(CC) $(CFLAGS) -o $@ $< $(LIB)

build/sanitized/%: programs/%.c $(LIB) $(HEADERS)
	@mkdir -p build/sanitized
	$(CC) $(SANITIZE) -o $@ $< $(LIB)

check: build/experiments build/sanitized/experiments
	python3 reference/derive.py | diff - reference/OUTCOMES.txt
	build/experiments | diff - reference/OUTCOMES.txt
	build/sanitized/experiments | diff - reference/OUTCOMES.txt

clean:
	rm -rf build

.PHONY: all check clean
