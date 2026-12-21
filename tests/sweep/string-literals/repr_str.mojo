def main():
    print("{!r}|{!r}|{!r}|{!r}|{!r}".format("\r", "\x80", "\u00a0", "\u2028", "\U0001F600"))
    print("{!r}|{!r}|{!r}".format("", "'", "\"'"))
    print("{!r}|{!r}".format("\x00", "\x1b"))
