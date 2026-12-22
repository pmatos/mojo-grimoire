from std.memory import alloc, dealloc


def main():
    var a = alloc[Int]({length = 2})
    dealloc(a^)
    dealloc(a^)
