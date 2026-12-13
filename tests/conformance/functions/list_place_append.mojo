def inc(x: Int) -> Int:
    return x + 1

def main():
    var h = inc
    var fs: List[def(Int) thin -> Int] = []
    fs.append(h)
    print(fs[0](1))
