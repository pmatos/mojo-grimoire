def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def main():
    var gs: List[def(f: def(x: Int) thin -> Int) thin -> Int] = [apply]
    var fs: List[def(def(Int) thin raises -> Int) thin -> Int] = []
    fs.extend(gs)
    print(len(fs))
