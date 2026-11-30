#!/bin/bash
# unmix.sh STATE OUT: a ruler's copy of a state whose terrain line holds the word `mixed`, with the word taken out, for a binary built before the word (the rulers read the field alone, never the terrain)
sed -e '/^terrain /s/ mixed$//' -e '/^terrain /s/ mixed / /' "$1" > "$2"; grep -n '^terrain ' "$2" | cut -c1-120
