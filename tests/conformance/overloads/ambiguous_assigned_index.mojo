def f(x: Int) -> Int:
    return 1
def f(var x: Int) -> Int:
    return 2
def main():
    var a = 1
    var l = [1, 2, 3]
    l[f(a + 1)] = 5
    print(l[0])
