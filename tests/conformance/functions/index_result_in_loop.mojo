def inc(x: Int) -> Int:
    return x + 1


def dec(x: Int) -> Int:
    return x - 1


def main():
    var fs: List[def(Int) thin -> Int] = [inc, dec]
    var i = 0
    while i < 2:
        print(fs[i](10))
        i += 1
        continue
