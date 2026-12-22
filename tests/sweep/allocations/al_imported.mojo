from std.memory import Layout, Allocation, alloc, dealloc


def main():
    var a = alloc(Layout[UInt8](length=3))
    dealloc(a^)
