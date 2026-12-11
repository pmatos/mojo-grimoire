def f(a: Bool) -> Bool:
    return a

def g(a: List[Bool]) -> Int:
    return 1

def main():
    var x = 1
    var bs: List[Bool] = [True]
    print(bs == [[1], [1, []]])
