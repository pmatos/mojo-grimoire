def main():
    var s = String("abab")
    print(s.replace(new="x", old="a"), s.find(start=1, substr="a"), s.startswith("b", start=1), s.split(sep="b"), s.join(elems=[1, 2]))
