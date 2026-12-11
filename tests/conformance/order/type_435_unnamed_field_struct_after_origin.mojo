def f(imm n: Int, s: S) -> ref [n] Int:
    return n


struct S:
    var t: T


struct T(Nope):
    var x: Int


def main():
    print(1)
