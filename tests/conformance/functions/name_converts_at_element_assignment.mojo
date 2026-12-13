def inc(x: Int) -> Int:
    return x + 1

def dbl(x: Int) -> Int:
    return x * 2

def main():
    var hs: List[def(var Int) thin -> Int] = [inc]
    hs[0] = dbl
    print(hs[0](3))
