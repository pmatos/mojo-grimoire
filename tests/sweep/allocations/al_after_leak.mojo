from std.memory import ThinAllocation, alloc, dealloc


def main():
    var p = alloc[Int]({length = 1}).unsafe_leak()
    p.unsafe_write(1)
    print(p[])
    dealloc(ThinAllocation(unsafe_owned_ptr=p).unsafe_with_layout({length = 1}))
