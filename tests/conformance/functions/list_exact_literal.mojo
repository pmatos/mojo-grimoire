def inc(x: Int) -> Int:
    return x + 1

def main():
    var h = inc
    var fs: List[def(x: Int) thin -> Int] = [h]
    print(fs[0](1))
