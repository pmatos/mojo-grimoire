def inc(x: Int) -> Int:
    return x + 1

def dbl(y: Int) -> Int:
    return y * 2

def sw(mut h: def(Int) thin -> Int):
    h = dbl

def main():
    var g = inc
    sw(g)
    print(g(5))
    _ = inc
