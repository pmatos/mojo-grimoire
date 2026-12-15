def apply(f: def(x: Int) thin raises -> Int) raises -> Int:
    return f(1)

def main():
    var gs: List[def(f: def(x: Int) thin raises -> Int) thin raises -> Int] = [apply]
    var fs: List[def(def(Int) thin -> Int) thin raises -> Int] = []
    fs.extend(gs)
    print(len(fs))
