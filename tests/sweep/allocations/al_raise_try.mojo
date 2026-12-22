from std.memory import alloc, dealloc


def bad(n: Int) raises -> Int:
    print("bad", n)
    if n > 0:
        raise Error("no")
    return n


def main():
    var a = alloc[Int]({length = 1})
    try:
        _ = bad(1)
    except:
        print("e")
    dealloc(a^)
    print("end")
