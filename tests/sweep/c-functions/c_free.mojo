from std.ffi import c_int, external_call


def main():
    var x = external_call["malloc", Int](8)
    external_call["free", NoneType](x)
    print("ok")
