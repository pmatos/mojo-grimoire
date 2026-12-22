from std.memory import OpaquePointer


def main():
    var a = 3
    var p: OpaquePointer[origin_of(a)] = Pointer(to=a).bitcast[NoneType]()
    print(p.bitcast[Int]()[])
