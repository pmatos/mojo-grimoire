def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def main():
    var a = 1
    if f(a + 1) == 1:
        print(1)
