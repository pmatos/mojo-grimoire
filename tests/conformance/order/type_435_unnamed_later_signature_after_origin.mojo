def f(imm n: Int) -> ref [n] Int:
    g()
    return n


def g(s: S):
    pass


struct S(Nope):
    var x: Int


def main():
    print(1)
