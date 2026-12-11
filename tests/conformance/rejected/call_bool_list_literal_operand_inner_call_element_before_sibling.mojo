def f2(a: Bool) -> Bool:
    return a

def gbb(a: List[List[Bool]]) -> Int:
    return 1

def main():
    var x = 1
    var b = True
    var bs: List[List[Bool]] = [[True]]
    print(bs == [[f2([1])], [x]])
