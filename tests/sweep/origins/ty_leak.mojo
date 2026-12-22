from std.memory import alloc


def main():
    var p = alloc[Int]({length = 2}).unsafe_leak()
    var q: Int = p
