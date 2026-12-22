from std.memory import alloc


def main():
    var a = alloc[Int]({length = 2})
    var p = a.unsafe_ptr()
    var q: Int = p
