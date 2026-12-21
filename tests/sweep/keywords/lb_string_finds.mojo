def main():
    var s = String("abab")
    print(s.rfind(start=0, substr="a"), s.endswith(suffix="b"), s.split(maxsplit=1, sep="b"))
