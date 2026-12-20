def f(s: String = "hi", b: Bool = True) -> String:
    if b:
        return s
    return "no"


def main():
    print(f())
    print(f("yo"))
    print(f("yo", False))
