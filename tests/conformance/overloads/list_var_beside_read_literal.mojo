def f(var x: List[Int]) -> Int:
    return 1
def f(x: List[Int]) -> Int:
    return 2
def main():
    var l = List[Int]()
    print(f([1]), f(l))
