def h(mut x: Int) -> Int:
    return 3

def h(var x: Int) -> Int:
    return 4

def g(mut x: Int) -> Int:
    return 5

def g(x: Bool) -> Int:
    return 6

def k(ref x: Int) -> Int:
    return 7

def k(var x: Int) -> Int:
    return 8

def main():
    var a = 9
    print(h(a[0]), k(a[0]))
