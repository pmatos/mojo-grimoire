def idt[T: Copyable, n: Int](a: T) -> T:
    print(n)
    return a.copy()
def main():
    var ps = [(1, "a"), (3, "b")]
    var ys = [idt[n=2](b) for (a, b) in ps if a > 1]
    for y in ys:
        print(y)
