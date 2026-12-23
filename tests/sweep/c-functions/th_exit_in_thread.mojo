from std.sys import exit


from std.ffi import external_call, c_int


def w(arg: Int) abi("C") -> Int:
    print("in")
    exit(4)


def main():
    var tid = UInt64(0)
    _ = external_call["pthread_create", c_int](Pointer(to=tid), Int(0), w, 41)
    _ = external_call["pthread_join", c_int](tid, Int(0))
    print("not here")
