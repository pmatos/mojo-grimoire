def f(x: Int, var l: List[Int]) -> Int:
    return 1
def f(var x: Int, var l: List[Int]) -> Int:
    return 2
def h(l: List[Int]) -> Int:
    var a = 1
    return f(a + 1, l^)
def main():
    print(h(List[Int]()))
