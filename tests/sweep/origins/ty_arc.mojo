from std.memory import ArcPointer


def main():
    var o = ArcPointer(3)
    var p = Pointer(to=o[])
    var q: Int = p
