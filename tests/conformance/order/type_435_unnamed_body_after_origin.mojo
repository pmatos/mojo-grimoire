def f(imm n: Int) -> ref [n] Int:
    var s = S(1)
    return n


@fieldwise_init
struct S(Nope):
    var x: Int


def main():
    print(1)
