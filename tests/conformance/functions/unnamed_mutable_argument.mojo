def f(imm mut: Int) -> Int:
    return mut + 1


def main():
    var g: def(mut: Int) thin -> Int = f
    print(g(1))
