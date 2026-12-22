from std.memory import alloc, dealloc


def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var a = alloc[Int]({length = 1})
    if num(1) == 1:
        dealloc(a^)
    else:
        dealloc(a^)
