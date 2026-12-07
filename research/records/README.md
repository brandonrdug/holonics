# Records

The dated records left the working tree on December 6, 2026: 5,303 record files and 7,969 receipt files, 5.0 million lines, which
every search of the tree had to pass through. They are whole, with their index and reading routes, at
[`fd10fe83`](https://github.com/brandonrdug/holonics/tree/fd10fe83/research/records)
([INDEX](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/INDEX.md),
[routes](https://github.com/brandonrdug/holonics/blob/fd10fe83/research/records/README.md)). A record is read there by its date and name:

```bash
git show fd10fe83:research/records/<name>
git grep -n '<term>' fd10fe83 -- research/records
```

What they established is in [SUMMARY](SUMMARY.md), by era. A new measurement changes a line of that page, of the
[State](../../README.md) or of the [network](../../docs/NETWORK.md).
The line names the commit and the command that reproduce it.
