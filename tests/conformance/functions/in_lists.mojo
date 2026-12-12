def inc(x: Int) -> Int:
    return x + 1

def dbl(x: Int) -> Int:
    return x * 2

def main():
    var xs = [inc, dbl]
    print(xs[1](3))
    xs[0] = dbl
    print(xs[0](4))
    var ys: List[def(Int) thin -> Int] = [inc, dbl]
    ys.append(inc)
    print(len(ys), ys[2](7))
    var i = 0
    while i < len(ys):
        print(ys[i](i))
        i += 1
