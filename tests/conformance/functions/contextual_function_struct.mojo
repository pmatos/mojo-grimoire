@fieldwise_init
struct mut:
    var n: Int


def value(x: mut) -> Int:
    return x.n


def main():
    var g: def(imm mut) thin -> Int = value
    print(g(mut(3)))
