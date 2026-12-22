from std.memory import OwnedPointer


def main():
    var o = OwnedPointer(3)
    var p = Pointer(to=o[])
    var q: Int = p
