def inc(x: Int) -> Int:
    return x + 1

def dbl(x: Int) -> Int:
    return x * 2

def pick(b: Bool) -> def(Int) thin -> Int:
    if b:
        return inc
    return dbl

def main():
    print(pick(True)(10))
    print(pick(False)(10))
    var f = pick(False)
    print(f(3))
