def inc(x: Int) -> Int:
    return x + 1

def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def apply2(f: def(Int) thin -> Int) -> Int:
    return f(2)

def main():
    var h = apply
    var fs: List[def(def(Int) thin -> Int) thin -> Int] = []
    fs.extend([h, True])
    print(len(fs))
