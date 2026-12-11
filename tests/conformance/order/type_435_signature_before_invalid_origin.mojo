def f(imm n: Int, s: S) -> ref [m] Int:
    return n


struct S(Nope):
    var x: Int


def main():
    print(1)
