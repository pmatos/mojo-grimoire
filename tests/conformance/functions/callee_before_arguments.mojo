def inc(x: Int) -> Int:
    print("inc")
    return x + 1

def dbl(x: Int) -> Int:
    print("dbl")
    return x * 2

def pick(b: Bool) -> def(Int) thin -> Int:
    print("pick")
    if b:
        return inc
    return dbl

def arg() -> Int:
    print("arg")
    return 3

def idx() -> Int:
    print("idx")
    return 1

def main():
    print(pick(True)(arg()))
    var fs = [inc, dbl]
    print(fs[idx()](arg()))
