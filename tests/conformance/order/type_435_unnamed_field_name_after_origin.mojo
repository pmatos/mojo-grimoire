def f(imm x: Int) -> ref [x] Int:
    return x


struct S(Nope):
    var x: Int


def main():
    print(1)
