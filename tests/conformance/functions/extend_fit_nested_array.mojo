def apply(f: def(x: Int) thin -> Int) -> Int:
    return f(1)

def main():
    var gs: Array[def(f: def(x: Int) thin -> Int) thin -> Int, 1] = [apply]
    var fs: List[def(def(Int) thin -> Int) thin -> Int] = []
    fs.extend(gs)
    print(len(fs))
