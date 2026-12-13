def inc(x: Int) -> Int:
    return x + 1

def apply(fs: def(x: Int) thin -> Int) -> Int:
    return fs(1)

def main():
    var h: def(def(y: Int) thin -> Int) thin -> Int = apply
    var fs: def(y: Int) thin -> Int = inc
    print(h(fs))
