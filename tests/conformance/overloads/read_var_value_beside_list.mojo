def mkl() -> List[Int]:
    return [1]

def f(x: Int, y: List[Int]) -> Int:
    return 1

def f(var x: Int, var y: List[Int]) -> Int:
    return 2

def main():
    var a = 1
    print(f(a + 1, mkl()))
