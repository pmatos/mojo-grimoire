def inc(x: Int) -> Int:
    return x + 1

def main():
    var h = inc
    var fs: Array[def(Int) thin -> Int, 1] = [h]
    print(fs[0](1))
