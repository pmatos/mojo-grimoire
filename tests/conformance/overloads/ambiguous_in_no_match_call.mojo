def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def k(x: Bool) -> Int:
    return 1
def k(x: List[Int]) -> Int:
    return 2
def main():
    var a = 1
    print(k(f(a + 1)))
