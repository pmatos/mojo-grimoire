from std.ffi import c_int, external_call


def main():
    print(external_call["pthread_attr_setstacksize", c_int](Int(0), 5))
