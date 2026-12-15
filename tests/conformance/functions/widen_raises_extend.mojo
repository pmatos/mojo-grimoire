def inc(x: Int) -> Int:
    return x + 1

def main() raises:
    var h = inc
    var fs: List[def(Int) thin raises -> Int] = []
    fs.extend([h])
    print(len(fs))
