def f(imm n: Int, s: S) -> ref [n] Int:
    return n


struct S(Nope):
    var x: Int


def main():
    print(1)
